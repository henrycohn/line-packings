module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1930

private def images : List Nat := [
  0x51014b4582449e775a66030904095440814bc9e4544ed2004c748c855a15118104368474aeb30808836a454aef3080874ec4542ad1100c5468675a6903893add2c89c6b0185285da8a3cab7a2ca11813ab0908100c726a255a67a808235e4c5222f056e9991cb19e2cac0ceb2e60231230118a138d492217100c445e8e62a71040cea2e60231236ca0645e840094fb80c41490e62a918914064ec8119d560086159509228f8918055e8e3091215db5800cb4cdc4342ce0205361154011cc518538d914742c6030924095461010726a695d636100eb2666855636100aa46c2449e73424e02055611568008235e4c5228f75d328308ba1802008c853892a5991940ceb2ea023123100c455110732d38da6c52055710060094833e4cb52257100cb2662552271008645e4c742ab0284c25608b3a674284ca46e023a679204aa3ee023227100c454ed0732a96100aa46e2449e77de33a09474b08011810936e47552b1180e85ea464d2ba214284ac4019cd1180e84ae46552b1180eb42a464d2b8a98245e8401a4f83934b11879a8404918083aca11a55042e9a91cb19e6c9808235a0c521f515ab3700cb4c584921ea11817a309003933b11833c68a991c0532d030914042adb9a4b2bd029baa60309040956800823564c521f785573b19c34b08001854912086dd6e008c8b11527d22c342ae0205661152a2050936e033965011cc518568d112742a6030924095600948312146caee92050b36a033965100c44564e62a370008234e0c521f58008235a4c521f5342ae600899d942122125008fbd18661140752c811a139114065e88119d1100c4522d07327492142856c4019cdb41c6456440094d008c8b1150951ec12a4803096819d412250028967199401a022399242a96941c645e840094d92142852c4019cd0214284a84019cd041c6456440094d03a66030904095499180726aa11a177a142952c401a0d8a98245a8401a4f8aa8203092419d6a80c41410e62a574918074eca11a158914065e88119d3880861514c7225715a15700cb4cd843004474a08532d53080a44244652ef118109290475a8d600861514e822573080893a04552ed30044742c853293611c054ed030914700823560c522571181042a8474aed3080883ac454aad1180e8224465aab1180eb22046526b80044355c8532d3b11805468e30912800c41490e62a971100c5490675a91008c82518e82a57100865518e822570114c1491471a16009062495073297300448510a63a570118a138d492216000c41410e62a55011805468e30912000861494c72215100c474ecc522153004474ec8532911180e45e44642ab,
  0x90435dd453233b40cea2e602312322a80732c811a1361016a262674d6361014ba62674d6351012a3ee2441a7019c41411462a57232c05468e30912011861495672215b204aa3e402322723260546ce30914011c6131568225400904355d2532374081495de4544ed22a40652c8119d14514284ac4019cd859c6456440094d1008891a0ab51ae40816a49e4544ed100883518a83ad3019c41411462a562004a640c8a59d374ea6030904095651012b3ea2441a783ac60309240954]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x64aac372ce7370ea80483873604bc1e166f356da13396e73396b1344d95339422322ce73112e82fa717296938296939305d602fa7162e68732db34328b04128b0422c63682b198b2acc9f296cb3296cb228b04027822b2604d925836724666018d35924665e18e80d1e1ad218d35a1e1aca18e80e23b6a822efd62164342046bd1f64ef1dc5f62046be1f64421dc5f41e19991e198d1dc5f51c1d571c1d561c1d551bb9970ecdb90ecd8915dd7f1464e91a6f5b1737250d4b4b15dd3d19eced0ecd1a18e8a117314416ace70ecdb80ecd8815dd601464e713e93912271711aad311aad7109f890f999e0ecdc30ecd930c4f2f0d4b4c0c32ad0c32c30b93070ae91509998908134b07e98006196305036b0483c7038361020635019250008dfa),
      (69, 0x52d45c52d45d24666b18e80023b6a722efd521644451c4a051c4a150b2a150b2a64faa2f4eba744db0ac0d4d2b2466594173191e1aaf4cefa323b6c022efda2164324a70c44b77f92163a64a70b04974ec2163a523c00122f2512164311f64dc4867bb1f642c4867c11e19594867b24716e84716e644d79146f7ff42c72245565245565342c72144d78f43d89a42c72015eb0e0ec83a15d7a84170cf4076e73057a815d7733f73e03ec30b3d522f15d7ba3cf5fe38f5dd15d7833b58c83ad45f15eb0c15d79d39713338f5dc06270b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x71d23371d23b71d23771d23271d23a71d23671d22f71d23171d23971d235702712704ab16f39976f113c0483856e83e91e16946d73996c4dc76c4dc56c4dbf6c4dc11e196d6b1a792466856af39f2466795670b369cd27683d3467528415dd7364739e63680115dd3166607165d45d63680315dd4764739f63680662a712553d21553da562a75e553d20553da462a76753a70b553d23553da753a7576156130ecd7d15dd8260725b5ff8245c5de35edd205eddfa5c44a15dd5d00ecd775dd5d25dd5d45dd5d75dd5d35dd5d15dd5d55c44a358ca7f54698159e4e10ecd7e15dd6315dd6157e2905bf7b65a62905453eb59e4e658d04053996c5469805399630ecd7815dd6255402557e29356724555402e5453ea53996f5399750483cb0483ca),
      (29, 0x77e07077e0715dd8205dd82115d616765dfa15d6145dd81c2466866af39e24667a56718415d60915d60575f82474f25b15d6085540265671bf55402f1f64e37373891f643b726f351e19694cf239683d38683d3771d230)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x24668218e80124666c18e80223b69a22efd32164450d4d270d4d2915d60e51dde350cf2350cf2724667018d35724668018e80624666a18e80723b69922efd221644201a7440ecdbf0ecd8f7bd5411464e67bd3eb7a3bf17913070ecdb70ecd8700c7281464ee00c6067912380d4d2c0f9a790ecdc50ecd947850400f999d0ecdc478472778472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x98979a8ec85397d35589a8a971e80882c6519545b19545b2939263939264963b0495453b9445359394729394738193cb92467f91cd0790c5b28f3e947fa9377fa9388449568ecf318de8888c94778b1c5d8b1c5e8a149d8a144c88687289a862886871873347861e2b861e2c7d1c168512098445eb839c85839ca882c5e681969380d3d77faa447ec5d87ec5db7d1d767cb9a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 5, 3, 0, 4, 1] 10 174 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 3, 0, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 5, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 3, 0, 5, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 5, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 3, 0, 5, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 5, 3, 0, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 4, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 4, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 3, 0, 5, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1930
