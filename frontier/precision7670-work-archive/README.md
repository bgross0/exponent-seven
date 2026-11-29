# Precision 7670 project work archive

This snapshot preserves 1,325 working files from the Precision's exponent-seven build directories. It includes the GRH progress dashboard and observer, Lean compatibility and certificate build helpers, first-row and census verification runs, original overlap programs, and intermediate experiments. Some logs record failed attempts. The dated receipts on the research branches identify the accepted results.

| Publication | Content |
| --- | --- |
| [Norm pilots, overlap and census](https://github.com/bgross0/exponent-seven/tree/5dd50fb/frontier/forced-norm-factors) | Lean proof sources, the original pilot witnesses, all 94 census shard logs, and the successful replays. |
| [E433 raw CM product](https://github.com/bgross0/exponent-seven/tree/8d38d83/research/bsd-localization/cm_product_transfer) | The original coefficient table and receipt and a generator that replays the compressed bytes. The archive also retains the original unmodified generator. |
| [Precision working files](precision-work.tar.gz) | Build drivers, numerical inputs, local dashboard sources, working proofs, original logs and receipts. [SHA-256 of every file](files.sha256). |

Extract into a new empty directory and verify the contents from the repository root.

```sh
src="$PWD/frontier/precision7670-work-archive"
dest=$(mktemp -d)
tar -xzf "$src/precision-work.tar.gz" -C "$dest"
(cd "$dest" && sha256sum --quiet -c "$src/files.sha256")
```

The scripts preserve their original paths and machine-specific parameters. For a new verification run, use the commands on the corresponding research branch. Toolchains, generated object files and dependency caches can be rebuilt from the pins in those branches.

Four historical commits from the local reflogs have archive tags. The right column identifies the later revisions used on the published research branches.

| Historical tag | Published successor |
| --- | --- |
| `archive/precision7670/superseded-bb708fb` | `11e7167` |
| `archive/precision7670/superseded-b8ba5e9` | `f535fa0` |
| `archive/precision7670/superseded-2517348` | `c56ea92` |
| `archive/precision7670/superseded-e411ca5` | `8e25bfa` |
