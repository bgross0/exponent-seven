# Overlap with the single-prime norm bound

Each of the 3,432,245,699 terms in the five published progressions already has a split-prime witness at most 199. For a prime conductor in this range the existing norm bound rules out exponent seven. The term count counts integers from the five progressions, including composites. The original two-prime obstruction remains a separate theorem. [Progressions and counts](../README.md)

From this directory run the following with Python 3 and a C++20 compiler. The Python program reads the five progressions from the pinned Lean source at commit `54c2418` and computes Legendre symbols with Euler's criterion. The C++ program independently marks explicit nonzero squares using the same five input rows.

```sh
python3 overlap.py
out=$(mktemp -d)
c++ -O3 -std=c++20 roots.cpp -o "$out/roots"
"$out/roots" < rows.txt
```

The original runs on the Precision are recorded in [the Python log](result.log) and [the C++ log](roots.log).
