# Cryptographic Timestamp Proof — paper_rna-ensemble-shape-cone (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rna-ensemble-shape-cone (v3)`
- **Proof Package Generated:** `2026-12-26 18:10:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `420d27d24d318e150d12dbccf67d95cf04163ed03882313222e6cbc409436668`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 18:10:29 UTC** (signed by DigiCert, serial `0xFEB52DC9C1EE2F771D0694197D64350B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 18:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rna_ensemble_shape_cone_v3.pdf` | 1,089,704 | `d6bc92f3404e6d1876c76f5a48c0955497b00c9c86d609d75ec0cb6eb9de73b9` |
| `rna_ensemble_shape_cone_v3.tex` | 159,977 | `6ff8602d60e36ce168b2721ac6a4b6c0e4498dad921f4ace22e9864de8a478a8` |
| `rna_ensemble_shape_cone_v3_source.zip` | 195,440 | `1510cea30b3d79ed80f1eb3d923d739b73357edfb7bc90d29bec80ea6cecca11` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `420d27d24d318e150d12dbccf67d95cf04163ed03882313222e6cbc409436668`) at **`2026-12-26 18:10:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rna_ensemble_shape_cone_v3.pdf.tsr` certifies `rna_ensemble_shape_cone_v3.pdf` (SHA-256 `d6bc92f3404e6d1876c76f5a48c0955497b00c9c86d609d75ec0cb6eb9de73b9`) at **`2026-12-26 18:10:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `420d27d24d318e150d12dbccf67d95cf04163ed03882313222e6cbc409436668`) — **Pending Bitcoin confirmation — submitted 2026-12-26 18:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rna_ensemble_shape_cone_v3.pdf.ots` certifies `rna_ensemble_shape_cone_v3.pdf` (SHA-256 `d6bc92f3404e6d1876c76f5a48c0955497b00c9c86d609d75ec0cb6eb9de73b9`) — **Pending Bitcoin confirmation — submitted 2026-12-26 18:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25663225
- **GitHub:** https://github.com/david44hello/paper_rna-ensemble-shape-cone/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25663225`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rna-ensemble-shape-cone/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rna-ensemble-shape-cone`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_rna-ensemble-shape-cone (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rna_ensemble_shape_cone_v3.pdf` and `rna_ensemble_shape_cone_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
