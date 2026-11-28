module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0902

private def images : List Nat := [
  0x340801224b6be82538c0232914cccc1008aa262f9028e2326989c6b90234511867247514e060114c7264c4080453a91382646522958cefa19440090e849a974eac2020612a004d5c4609533820c23aa992c6764c04755271ae1154e8c2010233806928402398988946011937c5353444022a897b6409100243d6d3c4543008a8b5e99d2202326938d6e00a2c22a8893ce00464a230ce48c110119349c6b7022023a6938d6d33102011517caaf6c6b2409660104e200cc9ad31a0a64019915a5f4154803326b4c5e271006655699c4483008a935f588946011947c6691408033aad5cd2c3288012212a3c0c4080453a71380ca200487424d120c022a0d9d5e251804649f58a62c5ce8e31002409d361804821541218601152a3e22430c022a12a3c489b8c02414ca00937184862a15941eda204b300917b0f3a28a8100028b08aa19127d1919a8807184891a881008e62a3534902011cc54406920402398a89dec9c68a2a0403218400952a3e235ba69ac0ad300696467571566019d250804a313195480121eb69e32a100243d6d3c6552004a8b5e749a0a20048ac9af9a404652233bd44026746384682c804d58e808d2599d240804a3151121c401a14935666204022a71a3d944080453a713895581804931c912184019d28556672880122b09358e9d544040c2455202327119dea129c601192a45207490234195594506100674aab489ca200cc8566902aae2326889c607204685593594cc4080455671782936115143ce333942011959a620938c24415469414408ce9b22b281e2332934c5651a64d5d607710039c169ab8ec200717267461d44020d45080483993aba69610103094662040229d3a44d02004892db57cd91a288071848619440090e84ab034902011cc551c69b0801410aa01d35119534123ab2335100e30900256703098a43c48ab8c02494c88a04019d56ad33050c2449b17957514dc60110a64602ab8c02214c99982011544ce2f130c023ab19a56014dc60110a6441230910aa9ed28206121d5549a51548033a6d5a6266804a954af8a41311a156a5657b204009125d5e7154803426f6ad340266c2384682c12611548a1e719a62011544c5ed3340244aa57c54034d8400a0853c122004a8b5e748a86011937c52b0240464e233bd42580ceacca98b0523008aa35f148204009125b5e7032335100e3090281804549b57a404ac1023298e980958184862a4f,
  0xcc820402524a7c5e022a7519da88bc0454aa33b50024e2e30a8a43448930c02520a780938b0c2a290e1224c3009472a002468c30a4a438548b0c02390a909146100683973012b2408cc741624518401a5072c48a2880341cc9890a200cc74e9112a2e200d2436a91c9abac0ee200808d14c999c91900f951513312399d4f8d18349006741020128c54a505100243a8d39009ac1cc12a672013373282544eeacd2c20206128804ca0e60955390098399412a67619020114e9d22c9c68a201c6120cc5100244dd0aca04009145b5e7656335100e3090254e0401a887b44a9b880351106c9ec3c68a2a04012a2c200d243aaca466a201c6120049b0c242a0ead6202326938d6e12184019d0acd6a14d8401910754545100664e297b0557100644a0b02ab03090c93ca025606121527b404ab8c242a506d00d9204623a0ba0a6c200c88397414dc4019106ac029b8803220d5805361006441cb00a74619c882ca0155c64415269691011d349c6b6b6517d1025980450984019c8856719808caa4e35b8408d144619d34b60fac90259804011c61220a955a013d44448d0ab68261006722135820f6c9025980433102011538beaf3aa919b0692004861006742ab989ca200ccacd31]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36080 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36081 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36082 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36083 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36084 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x1d8d0c8ece338763aec3b43e41d8ebb8ed0f94763af03b43e61c238785d27406c9a5a17527f12ab3b88d2b646ac036355fcc19b41586d6f0c6098360c1b750ba5860b415d45e3e342d06231683120306dd01833f62a18330381838a05a68065464032bbf0195e000caf044c7fc2263fe00c1f7d060fbe4227e62113f300c1d10860e8804aad0c25568211a56b88d2b68426a1621350908afbc0457ddc3d0de61c84420dadf186d6f903058a8182c53060daa8306d902e962a174b130a840084c2028223674111b3907040f83820901c0ff40e07fd060daa0306d8c1833e60c19f70586a902c354412069007030602851101428800659bc0032ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36085 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x3c5d38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36086 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4341d62119730f2e110827a1143410721196e4f2e266827a0440258d9f9c729007bce7e72b538410d9c208bcdeca7a6f65333e160c1f0af98926324472ef53d18a31e8c4e0f2e26473471e3a94739d96570ea57f0734f6d3840e08fcd02cdeb5463f340c3531431a98a10dac5806d62bd3521c29a90e0cd43a1e6a1d0d3408b91a045b866c86c674fcd19b21819570f492632e62442231220d184c8b4c264585e87470e421e170ae44b8571e5b393a2498c5110b0a8885852442c2e22161f1647d08acf87c567c50200f5e1007afc8707f84f851e2a37a7151bd3c66c1485083fc22175994863288707f44f850a2023e09011f10809ff45083a121c1fd93e145080d0e64068752618c9924c618966a3a49318b2498cc124c64c8e5df0442c3f21c2080fcd03480d0d03f340e),
      (37, 0x62333f4c3f5011cbbc512616c9784c84ab765255bc9cbd06e6508478498cbb110bb0920acd2708420482aba9c213288704327084c94798bc234d0211e62ee8d340745c185211972cf2ded0827a0c37af611bd7ac8a10900442eb2449f7f9c2107d00781c7084c721c1fc9c21318a108508465d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36087 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x15e2cfaaf16405689142b443dd563500803996540d40a98dc3949025ca365a421c208a84c5e93c5a749e2d3b4e157ea680a441833f49a02c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36088 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36089 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x1621412b111e65888f1ac44791622498b1124a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36090 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36091 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7cc2213d96f8deb0de6113f581b26cc860e88dc8845225566512ab2e27901b1c88422e4422a4f2036bc8c565e0b34eef2ae508afc80bddea93c884662335131220fbae1661db124c5088c776c492bae165dd10b30bd33515ea20fb658a18d4bf1ed962856cb143b9de26dcef13c182c577221158c105c8183646174b2d71029cb846e24183668de28eb6e818e36c2f541836660c1b200ba58b85d2c39a80b86d30644088da18bc7c755e227e6f5fbe379fbe36589c4d47eaed75aeb4d01f3b501701a60c86d1069668834aa6810699c5024cc3a795e99a2b2847c190172ac6125c620b350306c881836640c1b1f060cf583067941833c8c30da00586e830471109282e4ad0b443e1604af8e77d7c7d064941705e99abae80c600e0890b902be5b851701428d16a3468b22348),
      (28, 0x831778c15fa817a667ebd336683155fc15fa9d7a669d025a676cb1443f56825f453b5000dcf1c321b0e115b5fe5852fd39c97b2de18e1a0ac4c7f763847157d1f5caf510697a8844e140a77d1cfd060fc002e93b6f65be4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36092 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36093 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (90, 0xc4669c987ea723955fb658a11b2c506d9627f73bc4d39de261263278443dfd6cb13cb6589e23c20be6f5e9273bc48910f7c9b2c4e0d9626f8e2ce346da64a36d3226f651e3e1601440d44c8e558b18506c1fa24e0fd1274668ada33456519a2b30cd159e206a2f1639e08b1ce4c58e776206a36591f418932fcb9dbd3c668206e76f4e221ef9948635624cc843341028ab4404499b44986317103521881a8e91cab32206a443f449e19a3878cd1c506a8062353fe01a9ff08d4fee86a7ece3540341a9fb50d500d46a7f783347151a9fdd8d4fda41836243538ac1681d10bc7c6c5a08882d0445620b348306c441833c62a18321682230a05a655e2aab0e0f07868a99c3454906a7486353a29851cd72680ee41833c508034c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36094 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36095 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36096 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x25826332a111f9508934a844a2529a5a263fba0c1f7c498fcc24c7e63263f320c1d0fc98fd2a4c7e9621350c931facca536664c7eb0182c52060d84c9124d2440944111b3b90021b48010f18c24b60c1b08060ced02c3550120692050a23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36097 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36098 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (62, 0x2001ba3320a357f96153f4e7804cbf98263fbc0c1f80c997dde4cbef0113f590c1d1209559a046958cf23171932fc8989108e60ef55265f9044962c1a97e45b2bf20e777aa0c162c0ec678120acd12e4ac64798b88306c41bc51d8dd031d6d85eb0306c3c2e9634d3061c088da22bc4974debf986f3fbc1d8d87224fc051274486a3f596cafbc3657dde400c30804b1a350da20ec6c3e400c38c80b9663092e8306c381833c00b0dd15685cb1f0b0a97c73c07528ec3405eb0ec6c4174063a050a35)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36099 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36100 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x188cd99b2bf1d346058482b33b657e0db2bf048f3172469a04ce57dedb2befc6f5e9f449f7eb657dd9b2beeb395f6c6cafb7c6da4ca36d266804b198db498cd181b268c0ec7c2c253d18a29e5c4a4ea51c93658f49a30379bd69f5b2bf1ed95f843521c39a87444d022eb3440a73099174d10270b857205b393b8ab3fa1007ae668c1493441039a3048cd1039268c1413440f52618cc12cd48668c1473440f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36101 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x15e2b8cad0fb49d05764e82bc268c101346081)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36102 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36103 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x16668a4b23dd48ed604ec499f88f3170b014f6565e2caaec54b447aa6434285cf96596befe363b5965ae13f24f9655ebf01be3b5a9bae1394d6ccf2eb2f1635762a3a138e75561416a6f49751672ea138e821a08e67cb2c68682381dad4e200a4ba9c63214d3184a698c852ca06e926dfb47308ea138e8d1cc23e7cb2c947340aa39a07a00abd288f54a868503a138e121a140a84e388868236a138e2cf4c2127cb2a9407f9655accd4f965567a62f33d317b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36104 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x58872907670632c2e75810d80d70e45e5457592a2bb4401ccada02c3254576d363a05)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36105 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x5c05c72e04c376f432ab78e56da8479ad420636f6299b7a1d0dbc74c2d8877b6c1d50b5085ada84932926dfd6c1d59b5088100c3a4c06226203113201889980c490ed41de36a0f1a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36106 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 4, 5, 5, 5, 2, 1] 7 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2e616df730b86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36107 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36108 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36109 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36110 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36111 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 0, 4, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36112 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 0, 4, 5, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36113 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36114 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36115 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5dc29c2ee14e7740a87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36116 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x2f61eab7b0f56bd87ad5e02e4ef01729740a7c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36117 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36118 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x17c0cdc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36119 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 0, 4, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x3044e2f802c41bf14885f8a45efc444f7e222bbf10f85f882defc41837e2074)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0902
