module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0322

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (56, 0x40ad48a813611c6c155202cc8a84fa2246376340ad48a813611c6c1a01200682ace232745d72202cc8a84fa22465188010c2441d495d6c6d052018e9a851b228660a2231d3a815030916cf44b308033ab282c69739901196998557220ac5b623156a01c811a134e1e019d69905162a884732942976980f40944e122942976980f40944e121008d0a9153732c83e9f3404024aea451ed3d3d611d3a815030916c856611d3a815030916c857a280460a4e32217c6ad6280470a9032257d4e16280470a9032257d4df6280470a9032257e9e86280470a9032257e9e601142431d4b44f3ef35120c024a8e85d6dda59a598a13a602412773898588013aaa64ce9f2393404024aea451ed3d3c34802542cc23935f35f758801526a644e9e4a9b380461a0a1225563b27400461a4a1229771fa0190254a16a3cad5a5e012ce34d90aac6962f63014243094b3a70f3b000a0674916aacadbc4a12880332d0755336f422020ea9857921aaeddb2020ea9857921aaeddd120c024a8e85d6dda5a2020ea9857921aaf0fe201d699855821aae2fa0114ca09d241a1664ab5300480a92321f7f35f2394cb020811a555d1223156a01c811a134e0f01848911d453236c6ec1024682097a29ecb71f1010692897a322eefad0104a9199043ab645e0231d3a815030916cf4900948a10d663a70bd370280470a50321b583e91010692897a322edf9db518a13a602412773740020471855921aa853c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (69, 0x3400243aca23275bd845500460a4e32217c6d3bcaab1ba096100671305500460a4e32217c6a13400243aca23275bd8a7540461a0a1225763e37540461a0a1225763e67540461a0a122576902010c2441cb95aac4219bcaab1ba096100671315500460a4e32217c69f7540461a0a1225763e82026c4d5c35de06e3183400243aca23275bd87942976980f40944e272942976980f40944e273010c243a8b85a6c21233400243aca23275bd835500460a4e32217c6d2a4ad13b14971002d2b35500460a4e32217c6a03400243aca23275bd88a4ad13b14971002d2c7a4ad13b14971002d2ea00984538c9ac2f2b534010c24398b85ab321d5a4ad13b14971002d2c82394cb020811a5557675500470a50321b7d26450ad49b00971206f1aa5500470a50321b7d23b1200682ace2327457b78540461a4a121f771a78540461a4a121f771a96580480952321f4f344010c244a0da5d6e73e9ab2e91c1cb91804f87d5500470a50321b7d239202ac4ba035de46f1282026c4d5c35de06e31c1200682ace232745746942976980f40944e285942976980f40944e286b42556980f40944e1151200682a8e2327756275500470a50321b7d26340a966c80b819c477385500470a50321b7d23a1200682a8e2327756818540461a4a121f771a61028a7a0c56caf07163102886c8c55c2ee40a5010c2441cd95d756aa3302545c0834bacc781323156a01c811a13484150a979b00971206f18364c8035eb072c6969670104aa1a0d44aee7131942976980f40944e13d942976980f40944e28723156a01c811a134845010d0b898f42a54e74a658803567072c69689a0104a919cd442b663017540461a0a122576901011424598fa44f3ee58120c024a8e85d6ddc40302545c0834baec784385c8013aaa64ce9f256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (11, 0x64c047095032296efe1a4ad13b14971002d32364c047095032296efe06540480952321f6f498202ae4cd833c6ca6ff56540480952321f6f497ace176980f40944d385ace176980f40944d38ab4c0470950321b4ed7064c047095032296efdf6540480952321f6f49a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (24, 0x10c243aed82eb323c50104692a8d43e36ea4e6588033ab282c69739b64c047095032296ef6601142452ed7c4f3f104120c024aee8556dd69fb4d547880d41a04709eb4d547880d41a04709d7540461a0a12257697101142452ed93cf1e3039b0047095032296ed89a46d33b14971002e0e39b0047095032296ed88b30047095032254e7349d98a13aa024127749bab00480952321f6f4790126c4c6c33be8a6546ab00480952321f6f478012ae4de035b646ee6a9d98a13aa02412774a29b0047095032296ed8cacd567880d41a04721e5300470a9032257d27f7018454eb689c69e08a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackHints 5 15 76 [
      (27, 0x64d4405a22451e7b40d5500460a4e32217c6b15300470a9032257d4e45300470a9032257e9e97580461a0a1225563b38380461a4a1229771fb7580461a0a1225568cd0194243094b3a70f38550880332d0755336cd04b98405a6255227eb01408c024aee8556deac5ab80461a0a12257696e4b98405a6255227eab7a8ee95c1cd91804c149a8ee95c1cd91804c14a9d6176980f40944d380ab80461a0a1225768fe4b98405a6255227ec53b314405222449e7b0e9b51481322023a67449bb314405222449e7b129b314405222449e7b1f3b314405222449e7b0e8b51481322023a67447e1020674916aacadaae8b314405222449e7b128b314405222449e7b1f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 5, 2, 0, 1, 0, 1, 0] 9 382 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 7, 5, 2, 0, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 7, 5, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0322
