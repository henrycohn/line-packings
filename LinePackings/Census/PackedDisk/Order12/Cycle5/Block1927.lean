module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1927

private def images : List Nat := [
  0x10092830c8a2dd70118693a02452eb00950920c475e8d20053a998a8a6ee2004ca99ca9a6f033a15600899d94214917800cd5d5c40204db9a4f2aeb003091b09533be88ab2620388a41a170560db9a4b2bd023004eaca04626eb03897808d55b648732a20408a41a5701857a91d05a66c100caa2244646ef008d653888a4593011ca140cca225710092a2906836cf65eb0728899180265a620388a41a15011d65184c8d112032620388a41a1544a14118177a88cb566e62889818020185372890aa596919b00205671154012a6831c244aeb2014e808ccade4801266732c2442ab5c2a6936e0121e50484bb9a0d2a6ae0122a130d4921d6349b0020567115400a4622150732d400a0821992a2ace02a2293ea0321a5001c6111509228cadc09991cb19e2c7d111b09479b0806de4fa09078a8806d24fb09078a8807de51a09474b0807d251b09474b08081a4e02055611568d153b09874b880200d49094c7de08ab8d3600898d94275a660309040954ac0d74004d7c944bc0d24004d7d14492057800cd5d5c49180fa090d2c6ca83aa6030924095620051a198a4cece011c265a8642a510120263ac642a930118683ac244aab2004ca19ca4ced02004c748ca4d61701186855c244aeb941c6030944095681a4e020566115471013609553c6c861011b09533be8810092830c85ddd50118674ec2442abb4055700cb4cd843424e020566115402892130d4821d630812811c85d6cc0308e32856ac11211812411507d2cc118109110e6de8a118158110e6de4a35a0e020546115270086832c244aab80086b31c244aabb4d91a11477a040008ca241c8a32d3009462518883ad3011861514e822571290c048d4712161224a040d4611d6300509290475a8d71015808cc5de48008c474a08532d50090434a0a63ad5040ce020546115200086831c244aab100c893a04552ed041c60309240954100909290675a8d14910028967199470086b32824426b11808511928d2ce3004e8224465aab0184e221509b2d402054219928aace1100a41a4c7d2d0008c4742c853293100ca44244652ef2004c52246752f10008263a8642a5100086732824426b100c883ac454aad008865518e822572014c1491471a16101462518883ad31010624950732970118274eca41a153008e1514c822573004e25148832d3011c264ec642a91100c82518e82a57100883518a83ad3000861494c7221540a4a040d4611d65090c048d4712165080c448c475a91018448510a63a572018a138d49221601a041490e62a970104c5490675a91010cc1410ea2a570104c3490ab3a150104a640c8a59d3008c46468e42a57,
  0xa224fb09478b080bc2ad909077a880bca0fa09474b080ac24bb19c34b080bc24ba99c34b08071a15600899d94254662a3ee0321a593566a3ee012225710099d2eb19e2c2004c71a154aef2819d54004dbc9441008a41a547b6f01008891a146aeee5522293ee0321a5011c6131509229675a6682ea0121a57566682ee0121a52004a619d69a6b06caefa09078a880200d6a094c8be48819d24004dbd14440957800cdacdc4710099b2cb19e3410094938c86ae1720053a99cc4aef02004ea9a0c4aef2]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 0, 5, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x8635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x15e40214998f14999b041db01364031218e1041dbd019d9e019da41164ef10c5f60f46060ee4ee0d92380c12390b85590ac02e09f24508629306196f07d3ea0619750553e1040d5e0346bd02c72b018d58)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0x3b581c3a1264393c3e38c98237db20368fe2358dbd345355336dd61a59dd3270fc3177101e4f2730bdb21a5afa2aeb1d2f63b32ee3962df1bf2cc02f2bf3cc2ae55f29913c1a5f2528f6f12703e926053e251088248468238d4d2162f4221ac01fbc312162f320f3ad1e32a61fc1fd1fbc351e3e161d9c5e1c37411b8ea81a54e51975d71884bc17047b160e05)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x3c1d75)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x58d1a558d1a758d18858d18c58d18b58d13c58d14058d13f58d16658d168578cc8578cca568d6b568d6f568d6e55cfa355cfa454cfab54cfac44b5290eee9452f54f09f18552f54c42e26f53584552f5454adecb0eee9052f54a514549504bb6504bb547f3744670fa4fcff84fd3a847f3714670f74fcff94ec9554dcb3c4c63e44c63e342e27c4159c143712e4adf523e1a97415f1c4bf5084adf534ae11c4991d748e74b3d62fe47f37346710045a11e3d68073d634709f0b343717044b51f3d68023d633d09f18443716c42e26e41582140606b3f51383e1aa13d68003d6337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x596fd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x6560b56471c763eb4b62685362637b615493615ef4615489615eea60117a60118a5f12ae5e610e5d1dae5c9d975b84cd5a8469)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9274f29274f1916da1916e81916e808ce8072ecfa38ce8068bdef98ce80590ed048fc95285cb2c8ce804836e878ce7f68e6bbd8d2af88ce3462ecf9d8ce3472ecfa48ce3458ce3438bdef88bdef78ce3448ce3428beea98beea78a46668a4fa189466e894faa88b52788b52c878ccc54cfb5436e068240b67e74ad7df47b86478380ea5485ccfa8462ad836ec4466dde436e31823912436e378240b87e74be7e74bb7df4747df46e81e2e76b71b380ed61466e0f436f027f1dcd7e74ce7df4787c9a827bb6447a5a947672507672517965f376725278588372751c72751e7765e676724a76724975d87c74c2a573e5f1727525713ea97041c56fbe416e6c9f6dba3f6cf77c6b70d66a65d42ef6eb69053b68f62a2ee34d67f6406641ce6641d2),
      (15, 0x99cf0799cf0899cdea99cdeb98886898886a97c5ab97c5ac9664938bdef6966492956494944e11944e0c93f399)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1927
