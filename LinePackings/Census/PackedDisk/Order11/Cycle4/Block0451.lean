module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0451

private def images : List Nat := [
  0x144ac9f019da830053611d14aeaaa3d10908ad300717ce8c480cb28e4f8d189019651c532a31e0228e600a6c23a2a4d5527a215115a603004718558217371a040099242a913ce8f53402415e78ca8a680482a471acdcb019a574cc40099042a891d27172c0669552110068d18979012855ea19da81be51a312032cad78a0604d444d60d138c09a889ad5a271811511330344e3022a22675801023366b2bd106bab31156604a00408cdaacaf84808119b5595ef1ca34624065941221848651cb880707c989019659d04c301ea2262ea0986045444cc00708d0236485289164a804b8c279e51a312022c68809c604d845d5239d22c7808a3a4719518f01147010557198b826668208013a4a6504054914315b0722427181061175754c81020c22a4ea8986045444cdd0130c09a889ad1c26181151133ab84c3022a2266070986045444ce93130c07a8898808c941c65d10201190750cb92054719020418454a064100274d4ca2993011c2ac0c888d32a31e0228f11a69363c0451c54710064498a8028c119c49c10a429f09504569804545949012e30806928482468c7298e01202ac8c8129860111574250409c604d845d4047094c346889008c12a867c91005222330937214075446811b24288a8b254025c613802ac0d32ad2c55220230537190aa300470a703214c8a254115e60299144aa22bcc0ab8c81020c22a50435d4908ab302086ba93115660410d756622acc09a1aea444559806730402428a4480c988ce256085214f84aa22b4c0031c23409592150719020498455050710064518a9004a711864d61212204019537329253d10a88ad30050418047494ca1a0e10088a3152121460121363a8053d10908ad3000a7a213115a6001c64081061152]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18040 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18041 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18042 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18043 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18044 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18045 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18046 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 0, 1, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18047 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 1, 5, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18048 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 2, 0, 1, 5, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18049 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18050 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 2, 0, 1, 5, 3, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18051 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 5, 3, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18052 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18053 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18054 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 1, 5, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18055 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 1, 5, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18056 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 1, 5, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18057 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18058 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 1, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18059 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 3, 0, 1, 5, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18060 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 3, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18061 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 1, 5, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18062 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18063 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 1, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18064 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18065 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 1, 5, 3, 1, 0, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18066 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 5, 3, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18067 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 3, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18068 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 5, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18069 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 5, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18070 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18071 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18072 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x2f66d02d6def2d6e021426ee4f25ba4f25b94d26441215a24a0f5d1b12761b12731714cb490dba370b9d370b984638a74638a018387618388e18388f183877452e4e332e3f332e3e332e4c1425f92f662b0e5f240e658a2f66494379cb2f66142f663f437764417c6d2d6dab2d6dc73f71712a86772886752886763d81aa3d816d3a7ccd38710c3871161426ed1426781215a11b12581b12541714ba370b8b3516763312ed2f65fb2f65fa3050672a6f8a2a6f8d2f65f8286f88286f8b286f89286f8c2d6d842a6f87286f84286f852625e22409c82209662209652009671e094f1c4b7a1b1b731c3f091b1b7218583a171c871425fa0e601c1212151185330c57f90e40360c57f80c58060b0d420887a3073f2b04056b02056902056a00024f),
      (13, 0x597cd957718b57718d5425df538943518a303d815a2625e32f66c40e60770e65a72f66d32f66b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18073 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 1, 0, 0, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18074 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 0, 6, 3, 1, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (45, 0x76814d76814e76814f7681627681637581576625e573258273258f73259071254c2209816e4c8f0c57ef0c57ee6d82e76a853c6981640c57fd0c57fc0c57fb0c580a6625e4651fd8651fd5200982651fdb651fd7651fda651fd95b1f3b611fd05f1fde1714c46320e5611fd3611fd46320e36320e4611fd23312fd5f1fdd5d01975b1f3c3312f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18075 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 6, 3, 1, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (10, 0x7d1fa07d1fa37d1fa47f1f227d1fa27b00eb79133179131279132d5b1f21)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18076 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (62, 0x2209a9a55544a354aaa354aea354afa354a9a354aca354ada354ab9f359aa037d3a0385ba0385c9f359b2009aa9348649348619348629348639c383c9c37f89c384f9a1f8f9a1f8e872500980c729148148a09939348569148139148158a09b78a09539554259609b795542691481191481818389a332e3a332e3b93485993485a9148121714b63312e49348589348579148178f048c8a09948d24fe8a09b88924ff8725013312e184093d84093e84093f8408f18208e480000a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18077 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18078 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (31, 0xa731f5b8276fa73281af16c4b754f3a821b4aa57eda74337a823a2a7327ea73283a74338a7327fb457f2aa57f0aa57f1a73282a74336a82012a82005b20a0ab009b6351675a732e5af25c6ad2ddaa8273daa57eaa743b6a83925a732e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18079 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0451
