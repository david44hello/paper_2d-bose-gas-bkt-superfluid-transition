# Cryptographic Timestamp Proof — paper_2d-bose-gas-bkt-superfluid-transition (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-bose-gas-bkt-superfluid-transition (v3)`
- **Proof Package Generated:** `2026-12-23 12:30:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `192a4a948143918a02c269a69ed7317a63d54e1e9e9deab3899f09194897ce78`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:30:48 UTC** (signed by DigiCert, serial `0xCD8B8B8431325B48D568F4410CF5A913`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `2d_bose_gas_bkt_superfluid_transition_v3.pdf` | 630,413 | `2af18eb0e1cb56ae43daaf9d47331f81cb3edede2aadc7d5071e3311ee38ae91` |
| `2d_bose_gas_bkt_superfluid_transition_v3_source.zip` | 48,237 | `8582f5e67a51102aca5b8cc5a69e2db927ca35d3a6428a1ca0578326d76264d0` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `192a4a948143918a02c269a69ed7317a63d54e1e9e9deab3899f09194897ce78`) at **`2026-12-23 12:30:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `2d_bose_gas_bkt_superfluid_transition_v3.pdf.tsr` certifies `2d_bose_gas_bkt_superfluid_transition_v3.pdf` (SHA-256 `2af18eb0e1cb56ae43daaf9d47331f81cb3edede2aadc7d5071e3311ee38ae91`) at **`2026-12-23 12:30:48 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `192a4a948143918a02c269a69ed7317a63d54e1e9e9deab3899f09194897ce78`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `2d_bose_gas_bkt_superfluid_transition_v3.pdf.ots` certifies `2d_bose_gas_bkt_superfluid_transition_v3.pdf` (SHA-256 `2af18eb0e1cb56ae43daaf9d47331f81cb3edede2aadc7d5071e3311ee38ae91`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25563869
- **GitHub:** https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25563869`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `2d_bose_gas_bkt_superfluid_transition_v3.pdf` and `2d_bose_gas_bkt_superfluid_transition_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
