# Cryptographic Timestamp Proof — paper_2d-bose-gas-bkt-superfluid-transition (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-bose-gas-bkt-superfluid-transition (v1)`
- **Proof Package Generated:** `2026-12-20 01:47:03 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0cba6307f804989e0e6b058e76883e4114ca7736aa40fc31ddf48d9dbcf8f08c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 01:46:57 UTC** (signed by DigiCert, serial `0xB4B27D1AC7C4EC9B85337FE7C12A856E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980863 at 2026-12-20 02:14:23 UTC** (block hash `0000000000000000000202e117929890e4e8046bc5455df50b0c7fb0d8bb8c9e`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `2d_bose_gas_bkt_superfluid_transition_v1.pdf` | 618,895 | `59b89d21ae06b70bc716d9378c4e61c609cbe1fe7151ac211b75da69ba7f8633` |
| `2d_bose_gas_bkt_superfluid_transition_v1.tex` | 130,726 | `366366617f4b7d8a0dcef9ce577d10e0a25c785145126b69830c5de15ac3122c` |
| `SHA256SUMS` | 389 | `eb7a814f4333aede368146cbc0d1b5ad21894c7cbc40e50367f48291eef32357` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0cba6307f804989e0e6b058e76883e4114ca7736aa40fc31ddf48d9dbcf8f08c`) at **`2026-12-20 01:46:57 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_bose_gas_bkt_superfluid_transition_v1.pdf.tsr` certifies `2d_bose_gas_bkt_superfluid_transition_v1.pdf` (SHA-256 `59b89d21ae06b70bc716d9378c4e61c609cbe1fe7151ac211b75da69ba7f8633`) at **`2026-12-20 01:46:57 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0cba6307f804989e0e6b058e76883e4114ca7736aa40fc31ddf48d9dbcf8f08c`) — **Confirmed in Bitcoin block #980863 at `2026-12-20 02:14:23 UTC`** (block `0000000000000000000202e117929890e4e8046bc5455df50b0c7fb0d8bb8c9e`).
- **OpenTimestamps (`.ots`):** `2d_bose_gas_bkt_superfluid_transition_v1.pdf.ots` certifies `2d_bose_gas_bkt_superfluid_transition_v1.pdf` (SHA-256 `59b89d21ae06b70bc716d9378c4e61c609cbe1fe7151ac211b75da69ba7f8633`) — **Confirmed in Bitcoin block #980863 at `2026-12-20 02:14:23 UTC`** (block `0000000000000000000202e117929890e4e8046bc5455df50b0c7fb0d8bb8c9e`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-bose-gas-bkt-superfluid-transition (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_bose_gas_bkt_superfluid_transition_v1.pdf` and `2d_bose_gas_bkt_superfluid_transition_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
