// Discover the half-words used in the paper. The verified words are already
// stored in Rulers/Certificates. Standard-library shuffle implementations vary.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

class DifferenceCounts {
public:
    void reset(const std::vector<int>& half, int centre, int limit) {
        gaps.assign(half.rbegin(), half.rend());
        if (centre) gaps.push_back(2);
        gaps.insert(gaps.end(), half.begin(), half.end());
        cutoff = std::min(limit, static_cast<int>(gaps.size()));
        counts.assign(cutoff + 1, 0);
        for (int left = 0; left < static_cast<int>(gaps.size()); ++left) {
            int distance = 0;
            for (int right = left; right < static_cast<int>(gaps.size()); ++right) {
                distance += gaps[right];
                if (distance > cutoff) break;
                ++counts[distance];
            }
        }
        score = 0;
        for (int d = 1; d <= cutoff; ++d) score += penalty(counts[d], d);
    }

    void swap_mirrored(int a, int b, int half_size, int centre) {
        const std::array<int, 4> changed{
            half_size - 1 - b, half_size - 1 - a, half_size + centre + a, half_size + centre + b
        };
        update_changed(changed, -1);
        std::swap(gaps[changed[0]], gaps[changed[1]]);
        std::swap(gaps[changed[2]], gaps[changed[3]]);
        update_changed(changed, 1);
    }

    int score = 0;

private:
    static int penalty(int count, int d) {
        int excess = std::max(0, count - d + 1);
        return excess * excess;
    }

    // Charge an affected interval to its first changed position, exactly once.
    void update_changed(const std::array<int, 4>& changed, int delta) {
        int previous = -1;
        for (int pos : changed) {
            int left_sum = 0;
            for (int left = pos; left > previous; --left) {
                left_sum += gaps[left];
                if (left_sum > cutoff) break;
                int d = left_sum;
                for (int right = pos; d <= cutoff; ++right) {
                    score -= penalty(counts[d], d);
                    counts[d] += delta;
                    score += penalty(counts[d], d);
                    if (right + 1 == static_cast<int>(gaps.size())) break;
                    d += gaps[right + 1];
                }
            }
            previous = pos;
        }
    }

    int cutoff = 0;
    std::vector<int> gaps, counts;
};

int main() {
    std::mt19937 random(586282);
    std::uniform_real_distribution<double> uniform(0, 1);
    for (int q = 3; q <= 101; ++q) {
        std::vector<int> half;
        for (int d = 3; d <= q; ++d) half.insert(half.end(), (d - 1) / 2, d);
        const int half_size = static_cast<int>(half.size());
        const int mutable_size = half_size - (q - 1) / 2;
        std::shuffle(half.begin(), half.begin() + mutable_size, random);
        std::array<DifferenceCounts, 2> states;
        auto reset = [&]() {
            for (int c = 0; c < 2; ++c) states[c].reset(half, c, 4 * q);
        };
        auto score = [&]() { return states[0].score + states[1].score; };
        auto swap_pair = [&](int a, int b) {
            std::swap(half[a], half[b]);
            for (int c = 0; c < 2; ++c) states[c].swap_mirrored(a, b, half_size, c);
        };
        reset();
        auto best = half;
        int best_score = score();
        for (int epoch = 0; score() > 0; ++epoch) {
            if (epoch > 150 || mutable_size < 2)
                throw std::runtime_error("No witness within the search budget");
            if (epoch > 0 && epoch % 4 == 0) {
                half = best;
                reset();
            }
            const double initial_temperature = 0.6 + 0.25 * (epoch % 13);
            const int budget = 100 * mutable_size + 700;
            for (int step = 0; step < budget && score() > 0; ++step) {
                int a = random() % mutable_size;
                int b = random() % mutable_size;
                if (a > b) std::swap(a, b);
                if (half[a] == half[b]) continue;
                const int before = score();
                swap_pair(a, b);
                double temperature = initial_temperature * (1.0 - 0.96 * step / budget);
                if (score() > before && uniform(random) > std::exp((before - score()) / temperature)) {
                    swap_pair(a, b);
                } else if (score() < best_score) {
                    best_score = score();
                    best = half;
                }
            }
        }
        for (int c = 0; c < 2; ++c) {
            states[c].reset(half, c, 2 * half_size + 1);
            if (states[c].score) throw std::runtime_error("Full distance check failed");
        }
        std::cout << q;
        for (int gap : half) std::cout << ' ' << gap;
        std::cout << '\n';
    }
}
