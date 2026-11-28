module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0838

private def images : List Nat := [
  0x332b1100897aa51710099d4466add020133a88cd5c0cdaa0409b88a0091071812511915100fa48c24344033a8a24d2c88910990066add461a152004b921e2442a4019ab74e06012747298918954898047a59303aab11a092b640a4d62339256c050aac0671533600ce990025b510100ce428959b22244aa6011af54602012b24314f3b804540c2a490d8b0804ce8233962019904129253c4033a4a2428c4c98402634119cb019d240811611400114e30a504344893c0451e3460910a98046c94f928807d606121a07326234135595867548012e089514403e503090d849027d14601182200d042a8c93e402290233e2ca5448710065c5923204084a8c229ea0118811a3474e02449c605144619020365471151819d4408136115212204019ab7500811ab2831cb2b23470d33019656008a718559220a12204019b574e024388032e6ca4004520467c994a8910510137198620051a31c85480e30973a111069840255d0629120288c81854921e610095821cc54846012488298ea88803560873152308049d1cc52202200d1a290e64c46012b04298e988c024e8e429915091271014819a663aa2011335458a20234918487a84893080a40ce11804aca0a6392254aa6011af4c5e244984052065c54403eb23090d33291100897aa4254a26011e96504ea448032d2c90a93580ce2a62c122153008d7aa4683aa40096d44850448803356eab1c40267411a0b0115261855821ca011d240a9033450954803356e48048828809b8cc008ce92894821a67428a1024c22404549c6152086804883080938cb331d3100898aa8252246011f464448754c02360a902ac888ce4cd659008c8205471960119925128e441f3a3069880cb2800454102930ce110069b91462a06200557324854632abc0450ced4327470d310196590910610147196a0119240a8e340d283802415b45284893080ac0ce9091051015719920115040a8c339e2449440560663c0454902a30d0138068209462a429100f42a0665080929f5899891a4748ba6c3a880340027309242a82400d45120e64e27a4d4f60d24024738ba8c3a88001046ac90c74166700536120855194012061494878086155d05224d2018e9aaa682466831c201133551239c5d561d44032a6710025c11248e51751875100a90904019b07500411ab04298e9901592a0f3312363804818545224ca008e30a4a44004409f4930d05c262410065b994,
  0x1194408cf8ae6243a640197165048849c6051446008aa20467c59301194408d19b968100958498a79c045490233e8c8890ea90065cd91121f551013819824428c2024e32c488514404dc66008a94102a30ce9008a61855821d3121c4019716504401a4853994888c024dcc42a91118048d188549f433a640096d4418022a0615248788c02560e532694095281814611c60090e61254546667548012da881802451848494f6008a718549220e610099d0c254666751020458450144646933392330804ac10c549f033a8a1024c226267548012da8948c02560e5312398048a308e828ed342881026e22a20229c6152486b8d0a90025b512]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33520 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 6, 5, 3, 0, 4, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0xa05fa0402fce2a0d3e140bd78805eb81c2f200e179100056389cc8080854a01235df101ac1038d3ac4836da1d3a3e0e9678018cb34309b6e237e3b0e9675810a930246b6e2035170c1a3007ce8583a59ce1a2e480c22bc059e0f428650e042a7c091aef044ae901c69c00c1a8a0585b682022f80c65c20643b402152980cd11c06676e000ac8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33521 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 5, 3, 0, 4, 5, 2, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x5c16702c14aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33522 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 4, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33523 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 6, 5, 3, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33524 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 6, 5, 3, 0, 4, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33525 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 6, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33526 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33527 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 7, 5, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (64, 0x190a528c8563080694a31147c1889f38f463b8622ae232141d188a938c451ec6227cc311570188ad20c84fc4622a4c31154c190ad48c855f464290c3115a1188aa48c856d86429763215c11c21e10d443d0703aae3610e11b07860d847dc8a688e4034a31a89120d443c87a3a403610792110319008bac6a1d0a3e17301e8e530ec9bc86a24443510f01c0eae0d43ea06a1ede3611151a878a8d43ba46c1eec360fc31b091d0d8495862295c3114ad188a560d4481c6a24083115b0190aa78c856a0622b2e311596)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33528 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 5, 3, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x250f931287c946a1d0631150a2685989287c84920128460a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33529 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 7, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (71, 0xe0625470310438188f1c0c548e062b4ec4b1c3836881c1b481f48128fa3f083213713d13781e85e1c706d743818d21909ad8e0daa470317a7929df1c0c6b8c84dccac60ae5640c41c0e358d83780d4c0543861a61c21278e0715c70c35838425c1c0e328d83718ec512038615d3aaca01c833109e2fc0701a8e380cd213c616870c3843842793787a20e108bc9e6a984f18251c0e200d83720da7d0c6a40613438e90e186f8cc1604656bc13120a58e1084cc000dc5f0d412e2b4e96832b4b004a458010c2b16c0954e8a0a615003842342891b893c608c70388e360de3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33530 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 7, 5, 3, 0, 4, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (66, 0x7a6db83113fb1e8c7a0c85078622a6c3214bc190ae10f58a5c7a873e35112f1e8e970d841dc7c4c6e3d43291b092a8e0dbbc70321c3213df1e9b6a0f463a86428323836f41c0c898c84fbc6429083214b91c313a0e10db07039ea3610e01eb1478e189b47086b0381cc53fa15aa19a6547a8636843422419ec58e073ec6c2228361239188a638d449b06228c6311461188a2f8d447546a239e32157b188ae78c85480642a5e3d62a64031598f50edc7a87623511301e8ea58d447507a3a843610781b083b1fd87d47c4c703e2636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33531 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 5, 3, 0, 4, 5, 2, 1] 4 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0x1eb12e0f50cf5308074965d184a43b224d03306229f435101b248048a403ec09a165a8e286e462cc30f5895516b25e89121f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33532 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33533 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 7, 5, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x6c23f09e0f391ea1da0d448946a21e63d1d481a87d78d841e93c1d7e3e26351a871e0f85cc46c24ae9e0f811f0b9ba74a1d5343512351206)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33534 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 3, 0, 4, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33535 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 7, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33536 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 7, 5, 3, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33537 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 7, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33538 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 7, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33539 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 7, 5, 3, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33540 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 7, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33541 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 7, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33542 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 7, 5, 3, 0, 4, 5, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33543 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 7, 5, 3, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33544 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0xb02531560d5caec2c8d4c530aa835425105cd2e029fd6c6e78a10b7950856b2d469bd4214fca20b505085312cc8dc544153ab0253a5315a82b8e70158356ea62b4d541a992ac6abd504610a823135105cf298ad4548740ea10b7a50856ba9069f54416a8a10b89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33545 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xbc0b89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33546 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33547 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 3, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2b18282ccf9d0d0d486c32b9d599ceb3c97015667cde686d6e343665accf9c0d0d994ae3cc1571f12ab8e6dd86575076288e6b2f2030cae6de0b31ed665a96b32d41d564f1acc9deae3e247798961d8a231acbc94ef312b762d1e3ad6e6daccb54e959436b327a2b8d7c4e41984e71d83738ec0b946a0dc437f86f0abf3b1447b886dc9c204f6de63df599f361a1bfe95c7c426f0ec56e881d9a1bff5acb434d65a216d18992ccf9b8d0dff8d83ce46b2d0cb596881acb446ae3e32571f18ab8d7d15c7374d40ec3682cc5b4967bda0b314d0598f599f369a1c74da0b312ce03b0670199b3009e5962b76cb12db2b16ba2f8dea17c6f52c32ba62985323242bf508683cc727646393bab1494e97c6f56be37ac6292203049de9824efcc525126195d03049de5824efabe37aa),
      (96, 0x6c24ff3612802027923014a1b859cbac114a31b0940d014a19822944b61281202791ed84a076194d3b0ce761865353013c9080a50d405286186534cd83c706c1e36360f1b9b078e4f5298e6b2f25c25842212c212d65a2d7a94d6c1c957e0e4abb07255e3e900e9f47d9a0472ccef41428113de368c4cdb09418d83c796b2d12405285a02942b04502f822948c08e5a5b46268d84a0a6c1e3a341663602791b013c8c3c94c33612835ea532ef529b26194d130ca681ea5362c339d57a94cb30ca8adfc5184fc6905619514bc16641f8d3d2fc69e83aac9dbf1a715f0924ce71d856c243a30ce68db090e0d848726f2dc42cc925df4f4f4f8492837875bb61224db090ecd848b26a060e3612245ee040acb15bc2b16adacc92397c906ac32a2a29852f3612251ea4404c339a2),
      (3, 0x3612809865354c339da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33548 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 3, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33549 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33550 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (59, 0x42c9f2a2c53610b397451058f28429764a4eeb162baf559565c88b9e166704ca20b208593e4c58a66a02942f1639ce8b14ca404f23a1672e716299b6194d1c58e73d6a34b2a20b1d809706c74ce6a2c56ce6886b0571f24ab8e6fe325631162b608fc377ab8f341a47353192b1b91173648500ee3f0cab1d33988b15b42f8e079865742be381d5a8d46a842aee025bfb1b277e8d93bec64bc862c5773162b7a8ac21ec04f33a24727510318a8715e12cce0a566704f0c55ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33551 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x95092c3502af652247d270b7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33552 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33553 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x2cc8dc94415312e1f639605142c09449583564bb0b278b15aac48e4ee246940b33828510599284298d3435169a1a88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33554 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 5, 3, 0, 4, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33555 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33556 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 7, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x4d84ba262134f31097f9b097bcc839a6641c1f320e5599079acc8363a621e83320ebb990687cd09776621cb9310e169a0b6ecc83df6641b4b310e6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33557 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 5, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0xa0855ad1c5a50cc3f0f3b0a4fa2051551028f2864744f01a3ea38b489987dbe881452ec1aa4a191ae4e02a7e8815db433925780d36cf09d2a8216853f1ab69e15779689e327614cb380b64)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33558 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 5, 3, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33559 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 5, 3, 0, 4, 5, 2, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0838
