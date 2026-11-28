module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1980

private def images : List Nat := [
  0xa808cb20535b8d098910b10155b8cc1180475e4c4d60b3080455e0c7d112a32d1989474b8803080455a0c7d1126388034ec2442ab1180464a0a4d5d7310024598e84954118046410aa59d3a0910b90125b8cc7da48136a401a0b90910a90175b8cc7d144046c81199350912b90146c0ce7c94405e881199154a8fb80876c10262a91b80877c90292a8fb09078b080a2a4fb80876c1027d14405e4c309105522fb80876c90262a71b80877d1029204023ee662a918d94403e8c3091282040256c662a4f8204025e4662a8f659440468e30912b514403e4c3091078912b100bac0cc6da0814e84019cb8d18404ec8119cb5008ca2053b38d090910b100bab8cc55a8f880834cd868d14405e4e3090da2acf880834cd8650910b1013a38cca494405e0e3090d7aa55b80834c5863288015a906a24fb808ca20535b8d0159c604e88511917aa57a80876c10213080346885bad3b0910a10135b8cca8910b100b9b8cc1518404ec8819cba0910b10135b8cc138c0256ca8b269b8910a900b9b8cca008cb20535b8d0a8910b10135b8cc01848959cd2ae1595142046c67118930048a59d28a88c9d9c60468251189118047524c4de0bb51c60464251189110066490eb515178912b900bac0cca0912b900d5c0ce90910b900bab8cc1180465e134d5cb3080455e147c90d11804749155de0d1180464a154ddcb71a179100da204a041d5b88cb2b64850912b900dac0ce65a69880877d142732a9980878d94200954bc0cf2b51200910a900b9b8cc20048959955c0ce0008ca20535b8d00388cb08d35d6085008eb20556c0d21424db80cb4d5c4100d0b51534b88cac10204ec4619cb008ceb28956c11200910a10135b8cc1100664114bc94f8aa97780876c9028808cb20555b8d278912b10155c0cc6288015a868224f92a97789078b080a2a57780876c102138c0242ca4b2935008cb2053ab8d031002459907c95431002439928d15690910b10155b8cc5008ca20579b8d0552d1780876c902a2acf889079b080b2a91780876c9029510203ec66115150910b10159b8cc859c604e82511895008cb20549b8d0008cca28979b91030804559cca491032040259cc92a151100675148859936288015e868224f8490205e866114f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 8, 6, 3, 0, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 6, 3, 0, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 1, 8, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 8, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 8, 8, 6, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 1, 8, 8, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 8, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 8, 8, 6, 3, 0, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 8, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (44, 0x1f3944469fcca47b293074c21293c3e728c94fc811aa741026183e72804098490949d1f394a384fc06d3a1091c8e12391a3033f05c8aa8b91511418ac24726048e4b891c9912392624725848e4908133b0028c6204c7800a390014710028e60051bc00a3800146e0f8e7e1a9c082c2de8412560624040918000cc87001915)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x5062591a88f1025f2384fc4ad28615a504)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x3016125edd00b0d59161ad2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (67, 0x4727ed70b2e11cb4a235208372558709f2881347539c36b852fc8d3a911cadb234f18b093e88e4d1255a565b5c46b093f08e5952be8a92397c2aacbb08d51e0dc93f10262ab093ec6e4a72be8a81b9556aacbac6d3840816ea539c3a9cf4c040a460816b510284ea738694e70ca73db43fb56a7f6b0546d99a73d6037119c992965325331fd9a54ab4aa915131180821d533244ec306e24710c11e08140e4177847f6614f1f0588168c3aa66273d678dc4599a00d2239794372a90c838b190715)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0xb859648d4410812ee1c27cc369c746d3622e17975e7a063859f48d4010e139c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0xc0726cbdb9e161ab1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (32, 0x5c2ca246a1e8409788e13e70d4e4e1a9b248d4008e139d2395aa469e0dadd7f91c99c4abee0dcac89add8291cb286cc622472f759e1ff11aa38698ac4204c61add8234c53a698a76d314f19e1fe86a709239792cb14cd8861e310c3d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x1d0a4cb9a7367025c8c0727cbdb9b961ad85c2f42eec5dc70b3f11a80e1c2744586b65d0a62ba14c4734e6ae69cd1c09733812e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 9, 8, 6, 3, 0, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (18, 0x1f0a4744a25c7025cef8522df0a46c3a71c734e48e04b89c0971be147d854e4cfc4b72083a5401eb27e25bcf851e5e938f3c12dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 8, 6, 3, 0, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (2, 0x1f0b54459409)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (27, 0xf84ce278d96be133a7c2672204c0658a3d11a770234fb52c57527496ecb14799a4e3d329b1658ae808134693469f2c51fa4d1a849a34e93469b2a5c564d1a5c9a34c912f451c4c4634f95469f29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (72, 0x235021804f1af84002f3c79c42e877c2af48d3eb4b15971025df863a7a74387e18e5d937634469e15add8049bb1793763126ec664dd8b081316234fb9641d4c8d44891aa621025ef80501c3539b91aa1c0d4db97c1ffa743405e3ce2ba0e35625d2ac4ba3dc0911b61ef96a3d2ac83c0d49e3ba93c755278f2a4f20d49e3da93c7e204ce6c4ba308131ca93c575278aaa4f16549e31a93c5b5278beb8676561134aa38db52794698a05521771a37d2a1a9c0e84bcc041265a12f47425dca8df4c509788a12f49425e2684bd2d09773)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (60, 0x23501f804f1d70b2d0812ed10268aa7387170a6011a7532395b8469e356126391c9a34ab4aeb6ac606e4a00813145c2ca4204bc08e56b11a7846b76024726752afb96ac2230d9286204c5c5062611a8901025f18050203539c06a6dd2395c8469e5c6067f0b91561722a428315f4945611cb2cd1bdea472f8f2d57e11aa401026741b251c4098ee728a90d92a599a02036557e5aaf70d4e1e1b2aa035382041275c924ee091804364e4e3c5e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 9, 8, 6, 3, 0, 4, 1] 5 18 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x64949c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 9, 8, 6, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x1f0a463e147cd94edfac4c09f0a073e130c7c2676f851eb653b86b1301)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 8, 6, 3, 0, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 9, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 9, 8, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 9, 8, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 5, 9, 8, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 5, 9, 8, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 9, 8, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 9, 8, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1980
