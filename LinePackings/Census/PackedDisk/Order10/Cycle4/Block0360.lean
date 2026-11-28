module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0360

private def images : List Nat := [
  0x10c2441ed5cc043090e835732014c9c5233bc8092a2f48ced94404508ed43a6d12a203a48e83802411a754c808398999c6b201cc926271ae6b8246e3b0800098674d654c66b8a46e3b08001802411af544698cdcc3008a93448880ea23a0610088549ed2026c7260b19c8063a0992c6703846821656ca023008e64d2b030ce98965442606115143ce30488a8b0e34b810121c6695730388c9a9233c4714cdcb200cd01840229317b448200cc5ce2f03004508ef44048200ce6ae7101840221517b4027119389d2b12080331cb9c402611d382d2764c04508ef4424d12a203a48e74006611634cc04408d074d6d0344a880e923880309107b66b200c243a0d9ac023008c53e29120803299193c04119888add341802511f164d51610133392371840229319364812a203b08e12880339b38a650121e03a88c9c048780ea23270129e03a48c9284c880e92394c710133412312880341ed9a606009046bd5340806811ab74c4a200cc74e290124a1450d79cc050912695f1101c684da55a542300907266d7b552889240180640952645e51288033a0d9a5526101133923120067117164a0b9a46e3b08050880331c99c4043090e6ae7100944449a77c402200cc5a62f010c2431cb9c60d93cea1a48000880329898bdd38a46c3a88003a291b0ea200117246c3a88001048819ab74a717a46c3a88000888829a77c8117a46c3a8801280461933740ce009046c951138066113154852019844bd503380460931548c8009447c5930288c9b8e34c22a6101333923120c0239919ac0a30910795b33384022931934061008a4be0d120803317193c40821d2595a784c48780ea23010121e03a88c9404a780e923004309107b66b0404a780e923048011467c5931280461a2974c48019c45cd91138c0231528a4ce1008854a0d34002411af54c4801a046add3338402215193450019c45a592629c404cd048dc62004c5466992984044ce48c061008853e0d00984549e78a4d02004c53e6901102341cb9b4025119272627128c0241c99b4043090e8366b00880331cb8a40a6101133923008c0239898ac04119c85b61293d84044cb48e6e8a46c3a88020048819ab748006100f32d23,
  0x61308e92910008864327053c403208e929911008832a6e644c2038888b1521180e2320854840321c45c1930104c419ea84c04128c88b1d3328801450d9bc1171853435650458614d0e594126185143965110067326b4c4c40090a935f168912880ea239c03326458d319808a788ed441a254a203a48e11006731698c8440198a8a5f398910780ea23202449e03a88c80952780e9231c01220469d52320402414f9b440332244bd527c984044cb48c0f6101132d2311804531e98cc4c30091549e904dc61450d59413618514396554d84044ce48c4e300936452b32040249517b5e0232624acd012880349898bcc40090c7c553310024324f5444e300936262b320402414f93640232224acce6008e9892b34044019ca4c5925008c9892e341f36101132d23110066222f54802332645b910008ce9916d441937101132d239458403ccb48c460114e8a5930458403ccb48c4c3009353e292023253d0d38c809b15143ce374402411a7549239456e2b4c0330801291093e12011423b50e338801290d94404408ce6466b1218403ccb9c4cc1008a4c5f26c848880ea23952132203a48e33040221517ccce1008a6263364804508ef441d20198458d31128c0239914cdb212a203a48e6cc4a880e923a32011423b50e73040229278ca12121e03a88c1020e34d8959613129e03a48c8484a780e9231027980d2426b0110254a277b4c08205353da56bd52889240180650912695f140a060348e9ae206185343965901861450e59650011423b50e1020a24d8979d807185344165618801291093dc62004a43651809c602c8c9a4cc10088541d334002411af549065080f23251330402292f9404e200cc5a63204004508ed439862004a43e5103802411a7540065080d2262f018801290d83c007185143565819020348a93c0061851439650120614d0f6ac0471853441ab330402214f84dd30090469d5044002511e764942710113366948e717b0ea201426101133a69128c0239898cdd00090469d52011c61450d9ac483008c53e51011861450e9ac48200ca64e2f7b6513a86920004408d282daf]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14400 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 3, 2, 1, 0, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14401 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0x908fc0c42381092100613c00c27c0410a8030a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14402 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (80, 0x2db5185b6a20b24d90c1a412c93fe306a9c4351d931ec12b03645606c4a803b14a9df263d8652ae0898f650acc101595d2246fe0a35108acc521237ee228be04351e131ec227d4ea4c7b249626c11971e259c7a4660f090a291197af2265503f23c8843f11048921f91e23f23c07b8d48f71a80d97a43b5cd82e524050bd509d642382d4c6f95a8df2b405e60a350ad06a1438cdc550f3878334220668408b097b180a702f0324202870b0934161d0e2b42544875a091022145756263d0c4881088a53110d47a1e70ec398d906cbd10cd7501729c0285ed84eb6b0814f20ecc4c199a182f30f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14403 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xb83b4aa084d540fa05c2233d0a1004242152051a31a23523da04b6840584c0a44c0e53d4b0808a7118d0f291ecf25b3fc2c24e544c1da8697d4a46489e820cf8ce912d9c54d91da9d24713a48da6c8de4cae72995ccc76b9aa1948942c63897b88129192a4a5df3e33a68c68b4f8e2292da2d1612f491424d1d5cca023f74634527c711096d2fa2da7645b4e8898e9d0ca43a1638641dd4c808f6cfd1ee1f1c432db51a5926c4f4d099d9d1f2b036676752cec8a08acc0f1237f278a62cecea29d91293a02604660e8e60be1c318f3862523508f4dac648cd07e37016a2b4250488119b58cb36b1986ac408d04891a0901341222682460d048b99b1aa32634a6207e4c043517c1fb2e632a2f08405e1078bc213),
      (3, 0xaa0621540ac05c1c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14404 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x5805f0ae08cd5b874ab7114)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14405 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14406 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14407 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1146264c7bc098f7c39440e232f58228c983ccebae8d8b71a712ba4c4972c32ae58646e49b43370f03ce2ab80b83131e802294f43ce28879c546f3902de71f5b926c891b3f6db684243e1db2eb013d5046bb192d5731da659234086a0f33b6ce15603ce2fb38f006624da1e7184b6d3f1649f91834fe4c7b98ac0d4131ee8263dde2b314048dfe88a306263dce4c7bb88cb8e92ce54232f5acacafd746c732080c5d1b14ba36318d9032e585f5cb0b2c44b4172c2c04eb26259cd2b3cb8c199838d41a60f389a3341e4584998b0e86131e842440a04529c079c4c6163b0c1a930335d4af90d75e54a813add896872833346066690ba4c4d72c31ad98f8259cec4b46601998403334a5a94bab52b8567971033349),
      (4, 0x263de24c7be5c05c28acc4f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14408 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x26240c4c4839c07f61e13d526240a4c4835ca2043b13c60f1cb6ea099c3c840879088701fd6e84d803c8400790876ca2b4d945643c83f078e5c0f211e1e42383c8481311fb3c27b04c47e8ac0d39311fd2623f2784f78f09f29311fc2623f00cc8758d90283321c06643c3505a03c83c8790747426ca24409c3c83c39f1f806648a0cc91c1990f833248)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14409 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x1901f73208365d2628b9617a028b5c045a18204b903650e028c84045cb5a83d6b50a71f42b992ce497f16d02c3a15f856727a07f3e33b04b6739f4a5eae8d8d7c1416f62255eac2e2e58575cb0ac929784f8ced231a153e38b84b6b08584993cc8ce78c99cef6dd8fd1f29f1c5b494bc07c6764fd1f01f1c5a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14410 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 7 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x5e0310bc211)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14411 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14412 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 3, 2, 1, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14413 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x4783088e055d1a24be3243b43489989115317a5622906cc488aa5f343f1078ce1ed00c348b48502770908a60c0684180d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14414 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1f91d75d246a8843c0fc8dd1f91b95b26d6b2b9c565737acae65595cc6aeb9a43d9bbaacbb53d1e9a7e4bd46892da5c78f3f25da1a44c541a12a93c7350692a9f752d3632f87b3f94b8f227aa35d001b7a003cd400a5a900725200e3a301473f1b1a80279cfc639a210ef4226467a3c3cf47a7a009e93f25ee7629c4fc9779d8a650d22ce7a7eccf546c9d8a5f2d2de67042f8c1a409696ee5606d0a803bcb4b7a969fcf1a236e6e4fb891bfa9a51a92d2de25a7f3424022992e0b0f38807e477cc07fb1f91dd27c5465d8cb8f71a31be56d28ca924f8b60d42a89697072d3fae1204f46892e8d1d00244090a35d54b4b8295e32f28cb724f8ddc930f79261f124c3f21202bc24203910f4522519e41875c830ef),
      (8, 0x9f92d91a236a97025cfc96b992e095597667e3628fc8ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14415 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (69, 0x5d1769aacbb73f1b0ed46af5cd3849f8c6f60225ad497bd797d6b1b0b5636152cac2adc6e18aacbb93d1e127a3d1db8b0aa5c7993f25d21a45945e94cb1dd7d4b8e3ad94dbd2e3ce9e9fad3d51a2d497b58d860b431bb676766ab2f04887a0b3b8b54b8f8244a32d8d852b2b0a763baf6971fed001e9a003cf4007a2800f550029ba00531400a6a800f5d0029ca300f346029e7e3625004f59f8c7160225ebcbeacf47859e8f494013da7e4bacec5338691633d3f5e7aa34cec530910f434013de44a334ec531)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14416 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14417 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (56, 0x6407957f1806f632fbd88995d262aba4c5e3ca24dec6e9bd8e96c417a20806c479450bd93c57b3a997c2a5dec65e7b1130ba4c5b0e4dae154a2bd8dd18321e3029a45ec9e18f1f871e3f123c7e5b8c79a8f16951e2dad6a27baf8531bd8e957b3a963852fc70af421076b7f180af63305f08761f91c03f237e144a5dec6eabd8e981713b954064aa80938512cd7b278e1474f05c503bc80ff790316f2069dd884c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14418 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 3, 2, 1, 0, 0, 3, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14419 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 2, 1, 0, 0, 3, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14420 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 3, 2, 1, 0, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14421 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 3, 2, 1, 0, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14422 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 1, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14423 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 3, 2, 1, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x6a8170d49947a234c74e551694e93d11803a22a8b423fd6847f9cfa50d9049b738847660853c824dd98215736855e60854cb04799502b726094e387f8c70ff98e1fef209436387f9c70ff58d05c3158c462423c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14424 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 3, 2, 1, 0, 0, 3, 1] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x69cd31d690a9b242af628476b8ca3d690ab9f49bb3e936eb4853)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14425 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 3, 2, 1, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14426 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 2, 1, 0, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x6847fbd08ff9a11fe36c094ed00ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14427 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1aa0553540c26a8193e4920fce141398051724906e591abcb235392470f1d73be3ae79c75ceb844b9f14885e29107a56827844cd7000e5df108dbcc64b7605de2423ac484778908fb72043ee4089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14428 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (31, 0x1ae3cffa46062912035223eea448135c7f87148803e20ebd92a93628626c50c53e20f9ae3abfb475deb8b14e9181bd74de3a2c2ef4585bd7171bc521fcf8e24f64c03eba6efd16187a8c6ff48c09e8b0c5c521875c4f96b8aab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14429 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14430 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (14, 0x3bc073f780e8ee0149de03a7b8052f2c8d1e591a5cb234fc64d5714884f00279de0387bc0717700a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14431 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 3, 2, 1, 0, 0, 3, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14432 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 3, 2, 1, 0, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14433 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 2, 1, 0, 0, 3, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14434 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 1, 0, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14435 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14436 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14437 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14438 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x7b09cff581abe814abcc5fb7949d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14439 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0xfa01abf32fdbe24e7fb89d0)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0360
