module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1264

private def images : List Nat := [
  0x128c02424963af43304023ad25221561880152f2429f1128c02221663a7592ad4644e02392391902052ec22a2f53e54b900d8204664554b900f9204693d54b205161006a3d52b900d82046809c605aaa23269a3c48900978198abbe92544e023123010c243ab76c173bb6b282c6023927b548013232429e7120c0242b663a6b7259699011a28469a5968900fa284695c48800957198a3384024af15228d340402229362acf128c024a89742ed50880332b783933b25938900fa28468024615db443cab1d93564e20229e75088035a7573131a0102349b682caf7cad4544e023123942d453ce023123aa5938900fb2846a4848800977198a32002542d3611d55104034af5821af30102551f3b44ad8380461a5650914bc246051aa121e5bc29253ce0231237d048900978198a8d848a008b919ccbc848800957198ab50489008b819ccbd0489008b819cca214205a2e23267acad072c6023127009c681155b3133bcab072c60231270104a919d7821b58a8046091771a54b28046091571a125504890097819cc75cd0900944094c1480682ac9711944ba502516201acd601c485532bac67626d38900fa28467259599011b28467188015a7453229b018474d30aac67054d0b89457a24c3400243ad4511931200682a96711939c29672c60231271208032a9673271530047091781a5401942411d7a3233128c022256742adac27672c60231270104a61a56a222f0104aa1a16921edbc5547900d920460110234a8b836ef544046091671a54b45547900d9204600984555c79a6f0544046091771a5448ed375560341a5202cc8d1433be4855a547900d8204695d547a05161006a59527900d8204633840242f45224da49968a84971006010c243a8d5c2d3a5d4f8a05361006a59517900d9204685cd2a008f4094c659538900fa20466548015a32429e7a350205a2e22a67550046091671a12a2a577900d82046a49567a05161006bc9547a05161006bd1527900d820461208034af162a8f0110232a8d84aef1208032a93732d10110234a8b742ed558046091571a12550047091681a4db21919a85571006838d2a00964094cb2a917900d92046b31538900fa2046b514f8a0536100630250b89457a28c009c461a49ac2eb0104682acd9228fb51919a84971006010469298fa22d11200682ad571193558047091581a4d4514205a2e23267940d4b008f4094c138c025a7453229140c023ab65326955a917900d9204602a917900d92046031538900fa204600912b91878aa8ea4902059ec22a2701194b090b71a12008ceb11498b292bc902051ec22a2701154b88cd9220e04902051ec22a27,
  0x121f7a80938198a989b7a00c9511d03550204aec22a2fb89b5900c9511d0155c605a6a232293408014eeb436af15d840527033969158803566d72d313484025ea9545ed98154b88c56a20e150c025e6f6452ba8a16900c95118eb8152a88c56a20e13804656e79a57068a57a00c9511d0009b5900c9511d0a8a17900c95118e3404025e6953ead34d02042ec229f5bd448800937198a128c0242c963ab27dc48900958198aad848800937198a53e92b90098b0c253e54ba0456c0c093d54b90098b0c253e55b90098b0c28190204aec229f5809c605a6a2313505846711558224c05448800937198a33840242ac52257bc0d2a008f4094c8a98405a6233aa96394405a661229153e57a900d82046808c025aaa63a6900a047190bbca8db4d8a13aa6012098aa977900d920467d1568a05361006140c025aaa63a69148c0242ea63aa9341d7a805361148459919a85571006009148a8879d98e659d3aa84981006051919a84971006128c02228e84aed010c243af26c175302925d9e91b4b185c8013aa8532677548015a6853227010d0b89556a1f2120c024aec742ab5088035ab0731331200682a56711949400461a965090f9d98a13aa601209b5612339620118910106929f6ab4b105cd2789458a28cb518a13a660120962691b900f928464c58405a6233aab4c58404ea233aeba5c489008b819cc9b14405a261228f65944052261224fb514813226011d3b3144052261224fa5944049e61220db4448a008b919cc625c405a62342ab95d4fa2051610069514fb900d82046bc9cbac0c96100264dc405522342eba3e4815da0341658a58405a6233aab9a58405a2612a8f010d0b894d7a254b458404d2233aab010ceb89556a212a3d4405a223326964544052e61224fa2a4fb900d82046a3151b900f92046a494fb20516100664d4405a261228fbbd4404aa61220d7c544052e61224d5524fb900d8204665151b900f9204602a4fa900d8204603151a900f92046b4544051e61224d01196a890b71a12008ce991498b2d404544051e61224d5458405a6233aa9756575c0c56a04064544052c61224f53ed4890099b0c2a3e576a0455c0c0b0102351b092cafbc9d0332a201149a3d56890099b0c253e97890099b0c25459699009ab8c28b144052e61224f63944052e612251338801329042a5790a0605aac2392b048c243ac55c28c33040242cf52255130c02224b742f4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x1d4e971d31f024cb4b24a9052309032290da218f66218f232007771f09041d4cc31ead531e8f381d4e981d31f11bcc251c89631baac710c4790f5e1319e09210ddc019e09a0f5d351ad82019e07018dcf4170d1715915f15916d16114115917e12b28014d8cc13bf7e12cf0911de9010c4800f5e140d667b10ddc70d66890f5d360ed8460d66880ce2470b8b750a8d7a0b8b760a8d7b021b13021d79021b24021d8e021d8d090d55090d5a090cf4090d3f068ebc08009a0700bc069ada051da104996b0316b6021b2801198300014400016d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x323d973127623009432f8f672f8f242e07892d26f81bcba92cd3191bcc152b216d1baa92090cda2a90ec271131290c420f570a0ed83211de9c28dc56090cf527113526b6ea254189)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x380afd37a26d36b6f733b7aa350b1733b88e33b8be33b8e633b7a9350b1a33b88a33b8e533b8bd36b6f633b7a8350b1634b63533b8bc33b8e433b825)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x465c3c465c3e604e18604e175f18135ef0b15df65b3edb975c74ee5b6ce25a778e28dc3f28dc3e553e78594567594568513c4559456959456a581aa25740bd574100581aa05740bc5741015612d9553c94543c774750e846602d4660304bce155365c15366165365f928dc3a415e6b52e470513f6750e47b4f457e4eb7fd4eb7ff4da9d03edb183edb144c3e114c3e104750354750a23eda083eda00465f71465fce4bce2e4bce2d4a57924a57903edb713edb6c49784c4871d83edbe53edbdf28dc5028dc4f3ec3b63ec3b34750394750a4465f73465fcf45e95244637d43d2bc43d2bb3edbbe3edbbc42bbfa4153d92d27b441545940e2f440e2f33f49fe1bcbc61bcbb53edb5b1bcba73dd9a33cd3be3be2f83be2f63be2f73a60f33952fe),
      (96, 0x6b36c71bcb6b6a6fd928dc741ba9312d26fb1bcba87351ff72226641556c0ed83371f07528dc6e26b6e625417625417526b6e725417e25417d26b6eb25418370b6d970b6da33b8276fc79d1ba9ef581d354eb8146b4005474a99474a971bca5e3eda546e587c465a9c465a97465a9a6d4a16604bbd604bbc6c15b55f18146b40075ef0c5644a961bcb873edba56a7250497844686ce4685a9b69dc1f28dc40685a921ba959553e7966566d4c3e19474a5c665694665695674a0366568a66568966568b66567a66568c3ec3bc659a8c64267e63bacd64267d63bad0624f7c42bbf859454659454761455759454859454a59454959454b59454c581d374eb7e14eb7dd581d344eb7dc4eb7de5615ab4da9b74da9b8474c4b474c423eda44465c41),
      (9, 0x741d4333b88d741d4133b8896b36c51bca366e56a56d4d376c15ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x3edb1a4c3e1d47472346553e46553f6746f74a57943edb7383eaf33edbe728dc513ec3b91ba76b4bce396c14c61bcb0d1ba7cc8126cc1bc9ec6e543d8221688126d11bcb4080e8991bcbf87fb0311baa597a318c7daca77a31947daca87a31a51bcbd11baa2b3edbbf7e124c4153d77d9ac03f46f41bcbb63edb5c7cc5de7b67597a375275b0be75b0bd79090e780f7b778f4976077f75b19b75b19f75b1a575b1a075b1a375b19e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x84933a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 5, 2, 0, 4, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x8d93c58c28238c282489965f8bc21d8896ef87bd3b4c3d3b8ac21d8998288998275615e588967e86b0f386b1778997a1464bc2869d778892b38892b287bc17869d734c3d3c4c3d3a464bc185bd94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x36b752780b0336b7099021da780b068fa6bf8eaa46780b028eaa49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x543c6eb0bd2caf43c1aebe16ad96fab0bd5aaf43a1b0bdafaf43e1aebdd0ad96bdac40f0ab5232ab522cab523aab5225980886aa8e41970e8ba9072911d4a511d4aa11d4b10f577d0ed842a8716311d4860ce24941564a0ed841a75be0a75be8a68fc2a68fbfa68fc1a68fc0a5468da546a09808d4970e9511d4a411d4b0a4e3e1a3d2eaa24bf5a1c554a009e3a00aa79fbd0e9fbd259fbd559fbd9b9fbda99fbd209fbd509fbda49fbd989e099f9c90059c90519d0eba9c909a12b27d9bc15113bf739bc1909bc19c9bc14a9bc1549bc1699bc1939bc19f9bc1529bc1679bc19d9bc1919a969e999d949a96729a9697999d67999d8e999d90980ae9980b0a9808d29809c8970ebc9600789500a6949e6193997292182e01198791816a91816c),
      (50, 0x41556e0ed82da75df228dc71a68fa5a68fa2a68fa4a68fa3b54767b34908b4486aa4e5eaa4e5f628dc72a24e82a24e7ca009dea00aa2b34a2aa4e5eeac40f128dc68a24ed6b23c6f901077a00baa581a945740b55740f2581a93b1c08d5740f35612c5553c90543c7086bcd786bd4086bd6d86bd6cb1c139b1c15ab1c179b1c177af43c0aebe02513f65af43e0aebdc55740ee5740ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (87, 0x42bd761bcba4c4f3bfc323f74155720ed830c2f84728dc6f4750bf4660034bcf48c0ee8ac1f4fa28dc70c0eecdbfe6a94660010eebf433b821bed6e91ba9ea8bbec8bd36748bbec9581d384eb7d34eb7cf581d364eb7cd4eb7d15615ac4da9ad4da9af474c44465c3d465c3f4bce18ba74ec5b6ce6ba74ee28dc41bc51f1b9f301513c44b9f3024f4569581aa35740b95740f9581aa15740b85740fa5612da553c92543c744750e946602e4660314bce16ba74f5bb745cba74f828dc3b415e6db9f394513f66b8f0924f457d4eb7f04eb7f44da9c947503b4750a6465f74465fd044637eb7e0fd3edbbb42bd4641545bb673ad1bcbc01bcba23edb59b673b0b673af3952ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x36b6fa33b8b933b8b736b6f933b8b533b81d24cae924a79f30094c2f8f682f8f252e078d42bd7e1bcba52cd3821bcc132b211c1baa8f090cdf2a90ed271132290c430f57080ed82f11df1228dc57090cf727113611df0811df1110c4770f5e0f19e09310ddbf19e09b0f5d311ad82119e07118dcf5170d2315916015916e16114215917f12b27e0f5ca913bf7612cf0811deff10c47f0f5e10cff21710ddc6ce74fd0f5d320ed845ce74fe0ce248cd0ceacc914ccb90b6ca918d0127a0014aeac95bbdc8e083c7c16d090d56090d5b090cf6090d4027114508009b0700bdc6e28993997392182f011988c58469c5846a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x1bcbc1d52704b0b10eb0b1e84bce374747264655404eb82bd4dc694da9f2d330d24eb8034eb8054da9d286b18b86b0ac86b189b1ba74b1baadaf4477d2c4a1aeb2a6af4476af44cfaeb23d4eb829d108ad778f0fd0b1bcb1bab34bce38869d83474604869d5c4653e9869d7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 7, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x4bce3a6c14c78126c11bc9ed6e53c5e0aada7a1d847a1b237a1d8cdf1b2ede13376e4a1b6c149bdd9254dc3bfddc3bf2db9274d91695da9246d9169624a7446c149c4c3d3dd8c80ed788aed600d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 5, 2, 0, 4, 2, 0, 1] 9 383 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xe1135ee113616c1710e11340de133cde133d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 4, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 7, 5, 2, 0, 4, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 5, 2, 0, 4, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0xf41afbf3bbe2f3bbe4f22107f1bba2f1bba3f0a7ceef9e66ee2715ed27ceec211beb3be2eb3be4eaa715e991efe83ba3e83ba2e6bbb5e6bbade6bbb9e7b7a0e6bbbbe6bbb7e6bbb3e5832ae491f4e31e69e21e66)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1264
