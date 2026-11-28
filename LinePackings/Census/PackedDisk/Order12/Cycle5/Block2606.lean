module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2606

private def images : List Nat := [
  0x15e4a200d0439947808a95e834c58675d634d60c200d2835634de4e200d49808c4d6c78bd4202677a3082341cba900685e6d58d2e02675b388612991046f59288233989156ef9180853090145f7a214601193ab08033a7758d3189002552ef3a66c8808c4cec77d1428880464ee93be8a04d35b388612991ac0c023af348d6d04e37a28823398914eb7818085308e04675b30861214f9804a7de913a58474e8a1008685989352ef508089408c35e8a2004e8490d74eca1008685589352f2508088388c352f2408107308a9900675a3558d2c8246bad9d23008c451840094695df17a04022a913b6f27808ab46876c9028804a95e8f3a58435e8a2004c7411288804552f33bda805db58184e22912156ed818124288e036f58184e22912b808aa3e476c102928801229069df6b808a8be876c90215a75718104288c14eb7718104288cb204022a8c89df205eb37184c229107900244aed3c68a15eb36100a440ceba04022a9389deda9002442f369dea156f16100a448ce78804552f13b64814ef46100a440ce646c8100867555365e881008674d5164688100867595365e481008675151056ef9204a230d09008ab3e876c102ba8801225069df4a008a8bec76c9027804895e8d3c544156766100a440ceba04022a8c89df2a900244af069dea04eb78204a230ce046cc22a82449e765e2a2004e34914351020114e64e3765e8a2004e34112646ca2004e34914155c60118855a3305e0612244551ed959f4408103308a93ef4408103308a852f24080e3308a04ed0408c4651cb14e8c200c8859cb036f2408c47560b14ecc200c8855cb04eb0408c4659cbb1002442b369dea056f0408c464dcb956ed818081288e0364811a04756eb05e08119c464eab14d84019c885d7505608119c465a6b8808aa5e477b50278912bd1478b08035e481008e65151a900675a3358d2ca900685a6d58d2e046f461142449e714ed03008a651c9a2040229f13b6f24808cb46635d5c6828801225769df4b9002449ed3c68ab308033a7558d318308033ab758d336204022ad389df435e881008e64d514808c8cea35ddc69880465a293be8a98804559f13b6884808e9d6e35b6060267671182552270467661142451e714eb03008a659c9b204022a9389ded99002442f569deaa900244aed79e2a056ce3090454a0d91002451ed3c6cab0804551f13b64814eae300885599114ece300885519191002452ed79e2a35e081008e6515215984019c885573156ee30088545937808aa5e476c102351440090e83657a804895ded3c54405eae3090454a0d8100244af569dea35e481008e64554151440198874ed1,
  0x60d31b5240229e790d2fada00229a715a4c3009472150a808a85a434bd86a0d3165a40229e7b808a7d6434c5861564c300968214f352ed408128388aa808a7de476c10214ecc200ca441d51468a200d2439963564a200567410d8808a7de834cd869808c8de834adc634af0408157308a056f0408ca231d3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x15e42c22e7c10e9a6819c72919c7151c4db5171a6e2118fd20c64c1f96271f96651f95eb1e98b70e98d019d0a919d03e1d496719d0261d49881c514a1719501719531a2b211a2e2b1a2e30171a571a2e2c1a2e311a2e2d1b2a0902938d1a2e3519d0a719d03c19d09519d0241864ad1864af17194e17195116dfc016df5d15e4c213e7bd149a7513e7b41226800abad11191a00291da10a18e0aa1dd0ba7550f13420ba7a30ba7540f13430ba7a20e98d107b79a07b7a107b76c0d18cc0ca7e50ca7f90ca7720313620ca7fa0ca7730313630ba7580291db0aa1e5011eba011eb9011eb7091e9a091e99091e97080ddc0615d206159506151607b2470498e606159306151405a09a0498e501209b01209c03207f0120a20293ac01209e000618),
      (16, 0x1a21d51a21d31a21ce26218a2621872621842452c32452c423995a25454015e42d24676a15e4dc22e7bb23995922e7b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x2dd9522dd92a19c6c016d4fc0aae522cbe912b97902821462a28d929943728213706151c27a5851b29de0293a327a2b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x31271a3492e93127193327173492e83327161e98b432bd0032bd0232bd042e967f31272831272a31272c3092eb31272b31272d3092ec12267b2f919310a17f0615d10615920615111f96672e93a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 8 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x3db5593db55a3ab6243ab6233ba5933db54a3db54b1b29af0293863ba56d3ab5253ab52a3ab5243ab5293ba4783ba4803db5643ab6303ab62f3ba5a43ab51a3ab5203ab5193ab51f3ba46c3ba4743ab5373ab5363ba4ac3ab5323ab5313ba4943ab5343eaa533ba4993ab52f3eaa563ba483371ceb371cf0361b4f361b4d3514f6371cea371cef361b4e0293833514f5371cf8361b55361b543515000612843db55d3ab62a3ab6273ba59506128e3db5511b29b80293a43ba57b3ab5283ab52d3ab5273ab52c2824763ba4823c2b2c3c2e693c2e6a28257b3ab51d3ab5233ab51c3ab5223ba46f3ba4763ab53a3ab53928215939b24b382d732821500614eb371cd5361b41361b403514e1371cd9361b48361b473514e9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 0, 7, 7, 7, 6, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 0, 0, 7, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 0, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 7, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 0, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x4e371b4e3698479aeb4e371a4e3697479ae75298ac512a9b4227cf422a5a4d18ab512a9c4227d0422a5d4d189c4227d1422a5e422a1250266d4f91943f92fd4e37424e36d4479af44e37414e36d3479af24227e2422a674d18b84227e3422a68422a234c273a4091cb3f93064b34754a21df479af349346248218c479af146182546180845952f4595a54595e0441dde422a6943991e4227e4422a6a422a244125aa4093653f9305)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 0, 0, 7, 7, 7, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (83, 0x5c3d595bc3a05d3f5a5c3dae5bc3df5bc3de5a3dcc5a3dc15316b95c3d2b5bc3bf5bc3be5a3e145a3e005316f75298ab56aa5a56a7cf55aa9b4d18ac56aa2e56a77555aa874d189d56a74555aa7655aa751226864f919553134e5c3d5a5bc3a15d3f655c3daf5bc3e15bc3e05a3dd05a3dc55316bd5c3d2c5bc3c15bc3c05a3e165a3e025316fa56a77655aa884d18ba56a74655aa7855aa7755a7f64091d05313505718895bc3a44398c55c3db05bc3e65bc3e55a3dd15a3dc65316be5c3d2d5bc3c65bc3c55a3e175a3e035316fb5915e05915a559152f589808589825571b8755aa8b4d192f56a74a55aa7d55aa7c5425f240936a531351)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x68bc515d3f675d3f6668bc4668bc4f68bc5267647b6bf09268bc4768bc5364457e64457d68bc4868bc5068bc3268bc3463de6b63de6d68bc2d68bc356a647069739468bc2e68bc3365249d65249c4d18bd4d18bc4d18bb6524aa6524a967647d6667e96524a86524a44091cf4091ce4091cd10a12a5e92d35e92d64a188b4398c75e92cb5e92d45e92d74a188c5fe2bb5e92cc5e92d84a188d6445775e92cd5e92d55e92c15e92c348183f63de675e92bc5e92c448184062eeb85e92bd5e92c25e92c70615dc06159e0615261f96631f95ea611940611926601d30601d3245952b5897c04595a15898094595dd5898265e955d5e95634d19324d19305e954c5e955e5e95644a1b8a5fe2bd5e954d5e95674093694093684093675e955f5e95e7),
      (91, 0x68aaec68aaef68aae468aaed68aaf068aae568aaf168aae668aaee68aad468aad668aacf68aad768aad068aad55298b365214b65214f65214e4d18ae6521ab6521af6521ae4d189f6521ba6521b96521b86521b54f919810a17c7d5a297d5a287c622b7c622a5d3f5c5d3f5b70e6257b72797a755076f3936e50f06bf09179531e79531f64457c64457b6c9d727967a463d7d763d7d863deb463deb56e50ef63de6c78e38576f38c77487876f3726c9b0e756fa45298b15298b073e4a473e4a3744a43744a42744a74744a724d18af4d18ad73e42873e4277265637265647163fd7163fe4d18a04d189e70e6246de7e26fe9746de7d56e50ee6de75b50266c1226874f91974f91966c9d5310a17568bc4e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 0, 0, 7, 7, 7, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x8841ff8841fe5d3f6468c20088420168c1fe88420068c1ff80a0d668c1fb68c1fc68c1f968c1fd68c1fa80a0d7651fad651fac4d18b9651fb5651fb4651fb3651fb14091cc651fb28711cc5e9fb34398b95e9fb15e9fb45e9fac5e9fb55e9fad5e9fb25e9fa75e9fa95e9fa35e9faa5e9fa45e9fa85e9fab8713666520a64d192e5ea0ac6520ae5ea0a66520ac40936656a0756520b1808e1b860e19860e20860da1860e24860e2885064085064d838860828e67849f9b828e2e849f8c838ab9838acd838875838ac883886f828e68811ea4808de37f05a97e86327e862f7e85b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 0, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 0, 0, 7, 7, 7, 6, 4, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 7, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 7, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 7, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 0, 7, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 7, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 5, 0, 7, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 5, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 7, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 0, 7, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 0, 7, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 7, 7, 7, 6, 4, 1] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 7, 7, 7, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x8b87388986fc8a866b89870b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x7e873c7e86c48f87408f872d7e87087e867b7e87438f86c68f873f7e874d8e859e8d859c8c858b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 0, 6, 0, 7, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2606
