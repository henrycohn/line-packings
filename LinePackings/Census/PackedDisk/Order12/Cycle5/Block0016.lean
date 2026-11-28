module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0016

private def images : List Nat := [
  0xbc880855e919daa95880855e919daa12216200cc955ea01152408ceb55b001154408ce9ddb092880b55e919db00115211991bd1c8b30809522919deaa308095e2919deaa45239d984019cbbc5239d184019cbb2880951e919db0a288095de919db092880b520f38d2c92880a5a0f38d2c9de277d1440090d8dde7ac9440090d20048332978cd6e20048719968cd75b28807329138d3301196a284893cf13008c50910addf2a288065a4f38d3140804619d69ae34200ce409548ddb251002332978a66e92040342976956e1008a619d6acd3131002731548a6763080463910aae761100672150ab6763204084a8f695771d229bc9860114f3204084a976956e32040b3a1569573130c075a91495733204074257695759008a408ceb55b050912200cea5e2c95de7855a81008a90910200cca5dea011523090ea5e2c8dde7955a81008a0308a119d3ade08bd5e784da81008a01848231d59c6ca62880b524f38d319008a408ceaddb050912200ceade2cbd5e78cda81008a00910200cc955ea30804a39106ae7711006929914beb611006821527b6b6008cc51110addf230804741126aeb69d5238dd6e3008c11804839934aeb611804441d55b6f25008c408d0addf211006429948bef26288075a9138d330008a408ce9d5b01100642a577b6b0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0x633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (63, 0x15210842250590f1c5c217581e6860799d194953cb5b11943b422508f0f5a42288c48f405c21717085b5c1b2131e66581728d0059548409521014c7991496134c7995216164650404ccbe4650c919492465260f2d43465109089403c3c84f0f63261740e20fe06017cd004c304954b45eb0a721429ca8281e08985f526186883c1120680082906133a4c34aa90a72242afac0a72ac7afad1a2c3c29ca1169fd04b1e60c9c1829c7c06023c1807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (29, 0x1524614224f990ef45c2189706cb5491650893c123ac17079f547e6d90e675c218151f8c6438b91943f4224fd08a20123c49708635c2185706cc12b465194534224f448eeb42287c48ec85c1e817079e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (42, 0x6a2b85a88c76a1de1708645c1b357075a5c2b1d70aae7e19b601c786a2b81a88c6123bc1a87775c1e85f866c78701da8ae46a2328f0f596a1de57085e5c1b25707595c2b1970aad6c643db144b6a2b89a88c83c3c81c86ed744825b19127217d5b14586a2c0da8b026a2c15a8b046a2b8da88c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (6, 0x8e5219b209126186e21268060242105a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (74, 0xd8381b60e07d4380f60e08d8382750e04d8382b50e05e0361780d86e0361370d7fdc35fb60dbcd836f750db8d836fb60dbfd436e760dc0d436eb40627d018a340626cc17b7305eccc18daf9f96be7e66f9f8abe7e5ef9f9abe7e2ef9f98be7e2729f62ca7d8f29f61c67ceb19f39b649db0aad8c2ab670aada9049d2f9f8dbe7e3af9f9190496af9f8fbe7e4af9f85be7e42e93f0b65272d92779d1806cbe98af272699788ab178e997899049d641265a65e92997a5a65e8e99773a65dca812029d18026990e94645641256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (16, 0xf21cfbd06c2f41ceb305bef21c9f305d2f21d0bd06c1f41ce7c874cee2c4b9862ee816d3a062ee818c398630)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (2, 0xfc1677e059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0016
