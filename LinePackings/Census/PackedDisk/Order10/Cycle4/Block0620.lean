module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0620

private def images : List Nat := [
  0x500881198e84c0c2464f428e31c52c938ab300c0141c442993838cb93040224f17b26a2a0407a051928c0231c404d8a30911610099b84682c046204a74e2799011628c243e440458a3090f0322233933594128114f434e3800881194c74d06828409388c700903098a44a0813e4a3008c100d36111072d840464a3090f1ce2e4b0ea200699c16e3b0801a62e9b0ea2004024e06531c930092409cc546334808e38d6d300537110a645c40266c3095112206011af54848718046c15233a02011ab4cc4a818047c98914244019ed5a44e810066cd698090d3024a23806610025b910019c40097043400145c442987038cb8304022402434c08288e82c6e930e92020b1ba6c3a480121a0340ab9b848810066add3019ea121a58cc4a898047a59313a240196964813588ce495b014d60338a98b050580ce2a66c141a0338ab9a602538c0930899890e3020a2304a418047c59301146121ed84c48918046bd5133a020116964c4a918047c58902986121d389606720409b08a008ca221d0934402490663a0b32244009af54450910066adc9100d25120e624024308a849e7009503219279402410066add1019c81022c228114808c19dea0090e3020a230067284083089121e0228f193050400ce2ae6c01146121b074c48818046c94f331c2011335460e32e6c10089039823413359602438c09288c331c201131548403494473131331c2011734c5f13aa4c1a48033a220116964806828489b4af22a46009ed4400c9b88989c6b332220112f548138b08979c6b900d16110e58c4a918046bd31349a0128af8a452680d02ad2e04e223352b2bc10988cd4acaf14a20238e95b4134919158cef69a0a1024e224527808c3c52b13220238f34add34808c19e2a33a6201169645c6910025b51150904019ed84d934808e38d70409503024c2380e8308992c67100d26120e5a48034d427410d22a4600a2f4360014dc44298733a62011ab4c44c918047c52b71a040096d449a6820409b88a332620113153da2440c09288e7a851930c022506828409b88c980903098a43d86810025c90f50904019b074ccc988045c52f7890d3024a24200248c26290f6c0cb9b84022586710025c112,
  0x4530c29410e011c811a335b4cc990025b91033a64009704340244d84741475100f940c2434d0990025b50f33a481022c22802449847414733a4a1020c225f260d31019650114c30a7043804620467c5731220e3024a23048810067b5730118811a3372c48710066cd7133a681022c228cc910025b9100114e30a504350204dd0611474080d849c451c04520467c59333a640096d4422c70d330196501148119f264448710065c592121c401973646517808a19da81220c2024e32c48828809b8cc0114f40a4c3400454102930ce4094f3024c240c204e086114f30812429c4644f19a9ec1a4800288f944cc48cc014d848214f819ca1024c224460410e5119330051611c85484603510511d31180b8390464c4604dcc411510184b74088934460464c4114f0184b9b88883602410066b973999c81022c22a66610025b9106008e30a4a44202410066add2809040196e64980240c29290f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24800 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1a547e34a9706952d05559c08509a10a094213f98caad50aab3c109fe4367bd0c51a50da83431539c30aa90615f01952fc32a5fc3b35105557d0aab3410a14c214148428040da82c1b505062a7186154f0c2be22e57bc5b5be8b6b9316d728289b682aabd8ae83b0aab302ba0cc214118a27a30d9eec1b3dd04d720896ed8115e9221abe40eb24842723022c38109c683d71187ae240ecda807592c08b0e84271e0da4681b48c83692986d2510c24bc1624782c490058d4f0aaaf20454202aac884a83208505610a0141ca27004a2700944a0d31681a87a004ec5051d880380340701b00e05101c0a00759140700701161e01c06e085d0c10ba202177c03ac8e04587c0701c004653008ca2011b5c0236a804741),
      (96, 0x27116059a0c40251716683c08506259a0e0b341c86cf780da83649636cb342106d4172cd08610a0c0b338c15601e24b208599c5c3692a004a302710ea59a0c00251400e01c01c03a085bcc0700f0046d80698c44e22b821408834c5c1a54bc10a02cad4a904280f18a34631539492c6b84281a18a9c22dae58ab3a694aec224b2000d31809c43a04281b0698b003812410b7a0555a30aab361556742aacc85558f224986519e94213f11061c220ab204e20289abb612a8e8248c564917d88ec1f0115062248b0434d54829e09053c2051d840a3b00147618350fc06a1ec0d43e87f49d83945d1d31583c751c1ca2d0e98a91c9088374a546e94b858d95022a0e155694213fe8394590094580d31781a87c004ec7),
      (33, 0x16674e0aaaf8599d3c36a0c0615ee2e32121555e8b33a806cf772e321a075920b338396670503ac94599c183691a86d2550c24b85e24142aabb96674b009452013b18b8c8701d64401bfd25a5d3c0eb2300dfea008ca8011b64023a1004a31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24801 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4f09b29c1581382b0858c190b1836164274c278c984fae08567610ab0934fbca5ce1c0095800d320d106a225ce9a41d45883a7d500e570d2a3e1a54b634a964c27d4842b32085574999aac654d90ca9b310d5f0613ea82159c842abf4ccd58883e59106ad221055441aee8834512e74ba55d3b30a0e2599b3510821a481f14884c28ea9cd1ad95235b37469efe6141cc215bd984fa808568a10ab211532c22104d4420988835d110762a1c38042c7ea83ae490084c9f9dcd16d7207d77e8c28390aeb593d46fc78c880ed8fa9d341d39e42870cb18de1809bc2ce2f14b06c1e0ccabe6004aca3501026902d0cc652858aeb0b15da631eb4c28379957df318ec8655e1ccabc198c79c009592012b1c1a642984ecb),
      (88, 0x4ab5c6bb4af8b337fa207762d2e56bb4aeccacbc0046e36381fec5002d220841a4026615c548d6b591ad6ca34f135da57e10a4997695784291e440ef6881de9103a0969767042dfc085bfd8270baed2bc32b31cbb4ab8cac988046e2008dc0881d1d0e1c121c38442c7ec83b2fd7c9429f9dcb115dda7d77f57695e8429213d46fe6564d0cac982f07f732b3206564cccac97aed2ba32b31e6564c8ed8ba2e71453b62e2b7c5556ba122c7251386538b3cbf5639281c329e0095984e276158bc2804ac4572efcae5dfd58bc0ab9780562f0488411c1a6439389d65547620d320550d4b8d2a5d53ccbaa568d02156d220d7151026c9c1715382e0a8450a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24802 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24803 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x68a114eeae71d8e603650866ca114d942102c60b842b3a00957c83a8ac69515042b2f19536210acd9107cea2106646b5f410ad091082fa0ebb116d76010aca9a2844b3ab9f763a5c162ba9b8725804ac66f228ade44e9bc89e3791516f229ede4491bc892bad15c75a15eeb42c1bc8b23a507d6f230cde45f5bc8bfb79187738c26e33a19c673db94693728c1ae33a1dc673e33aa3265d448c9a9497696ab8292d6f22cae0a4c9b25f2b2ea1e6c97bebb4b19c149737916d6e26dc881d8d103b080465a008cb2d1715d9d500b6abae64d4aacba89593529b64be26c97ccdaaeb5b25ee32ea1f6c97c0c9a8dd97511326a3530a1b62badc5ac6e2352b090d9f30d235a1a2e2b33aa0766d280cda52197511b26a36),
      (96, 0x7e87a2cba5b1bca5d8427226f29781b48cc369293ec3fe0da4bade535002513028ebe01bf8cde52fc06fe3b794c0008ca4011b59f61fe8047407cd56ebb4b582149222077f440e865a5d9976963995954008dc2011d18fcddd2ed2d408524065655976962995955440ec4011970fc8159f9c023f205af765d11d5391850dc0856f0884181107641f9bbc30a1b42bad7d107cd1f902f3f3808663290c286499579d0095900a3ae4025153d28ad0850961b3de436a0cbd28600850a21b504de94358ae8360d9ee6eeae742138cbbab80084e381b48c43692805891d792b1c012891b28093c56406ca02af15904023280046d446b59a10a471103bf3650826e26bc011b7ddd5cfbbab9e085236d94225b2841b7135f),
      (7, 0xde532836a0abfd5ea7a4f4cde5325e93d386cf75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24804 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24805 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 6, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24806 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 6, 3, 0, 4, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (67, 0x10c0ef64261f418a4392ce09282fc60c527496703440eca01196e14397c245fb90a1bf21310e0059c400fb78f2d6f2bb31e50537ca0bf2801689003efa3cb5c49aa1d90986b0629a24b37786cf999113fd2142de4261c400b5b309c731e5f145758fc080988d9375002cce331e246c9948016831d6916364e1400b588cc78717172a2a14ec485ac870a1711029a1c288c303be83149506294a143974245fc80167d003ee6005a4c00fc28314e30439fe005af984e36810133002cf2005a3400b5d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24807 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 3, 0, 4, 5, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24808 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24809 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 6, 3, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x26002e4c005f9800893001265e1804bc2fe98009d3001466001c4c003d990f9d2f0b9e5e16d4c83a3990fa12f0b965e16c4c83a598043930063e5a1144c01fe9802c73220925a0eecb41c99907b33008e6600cdcc004198008f3000d66001dcc87d2990751321f4e641d4cc018b9802bf32209e641ee4c01989785e12f0bb65a0f24bc2df9785b92d07425e17acc00569800c930016e6002f4c00439800912f0bea5e17ccc004d9800a13000de6001e4c87cd9785c32f0b52641d14c87cf9785c12f0b4e641d24c021b98031d2d08625a0fdcc01629a0c812d074a5a0df4c83d896845b2d081e6011a4c02389803352f0ba65e1744b41de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24810 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 7, 6, 3, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (95, 0x13f251eaa1dcdb05fab60be3550f0a70036da45f2a607613f25195028bd4c7329fa44350178a6c047da45f1a6078541023e76036d3c517a607734a1ccad22fd518946a3128f3f25668205f2a0524a99d2946256670041cd80be9f928aa8145aa6399d19220b58bc336023ad22f85303c1a78a274c0ee2bc3955a45f9af0e33671926ca448d18943ad2d296522428c4a258c98d9f92b1612c7e9e28d578e8eaf19f95d22228c4ab56977e9b017b58223aaa1dd5585f3ab0bdd550f0e7003ace0070a48bdf4c0ec67e4a0aa0518a98e633f487aa02f1cd8090a48bdd4c0f0e7603ad040909d80e14f1462981dd528731a48be746250688447508796a08182a814967e749cf07969c01173b022e70042cd80c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24811 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 7, 6, 3, 0, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24812 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 6, 3, 0, 4, 5, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24813 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 4, 5, 4, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24814 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24815 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24816 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24817 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 4, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24818 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 1, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24819 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 4, 5, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24820 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24821 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 4, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24822 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24823 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24824 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 4, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24825 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 2, 0, 1, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24826 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 2, 0, 1, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24827 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 4, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24828 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 2, 0, 1, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24829 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 2, 0, 1, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24830 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 1, 4, 5, 4, 1] 6 54 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24831 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24832 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24833 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24834 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 1, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24835 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 4, 5, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24836 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24837 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24838 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 1, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24839 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 4, 5, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0620
