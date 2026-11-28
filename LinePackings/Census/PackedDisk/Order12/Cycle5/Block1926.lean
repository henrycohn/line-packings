module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1926

private def images : List Nat := [
  0x15004446ce62a67121f250091bd1869c480656c8119cb12a34600899d9c601237608cb9d1c801234608cb9d9c8a448064ec8119cb00a17411477ca8c00a12411477d2cc03606456440094f0448064e88119cb0020e209479b288b4c0253e90321a59c54cb1ea0239237da33500834d5868d94203092419d5232345004fbc90675533600878d94243ef23080bac08cb4dc6030904095423a00532d2309148d14cb1e602392375606030924095674135600879d94264d420389441a17a454cb1e602392385406936ea121e554675600834ddc68aa75600834ddc623140752c811a13b326e310158204a20194909477de089b936600878d142ab933600878d9422314074ec811a15010c263ad142a93b3ab03100d9204a0104683acd44aab75a06030924095423120752ca11a132312083aca11a5522a20652c8119d353e2245e8401a4d435e2952c401a0b53e2245a8401a4d22a60732c811a1522a2064ec8119d5a3e4ab1e2023123451e2936e401a0b8be8ab1e6023123012061314f92296695f2baea034123342ae600899d942a3237500877c902b3234500877c9022322055a8e30912921f6a09478b08023a60532d030914921b5b1a035b880449f4b09478b080b4173a19c34b08084975b19c34b08010088a1a4f6d970951f7500876c102ac173b19c34b0804918074eca11a153d22a93ee0121a5a49f7500876c102b51f2500876c1027aa8245e4401a0d7aac24524401a0d7c68ab1e60231231cd2eb2ea0341a502891bcaa33bda88918055e8e30912991c0532d030914921f4b09478b0809baa6030904095694175b19c34b0800204da5a2b2bcf31100cb2a354ccef8d1f7500876c9028d9f4500876c9026a242856c4019cb8914065e88119d37008235a12521b56c2a645e440094f6a28284ac4019cb65237500877c9026114074ec811a15449f6a09478b0808914064ec8119d599140732c811a157a282936e401a0b03893b1a035d5a80185283aa55dd2c449b5b1a035b88065a34500877c90230044742b35313701850b3a655d52c300447427653135a1140646c8119d37d24ab1e20231238aa8203092419d66008255250321f765e34500877c90245df4909478b080b3a66030904095485573b19c34b08075a66030904095471a16600899d142011c25519032257532620389441a16819d24004dbd1445522203092419d6bc1d4909076a880bc114909477b080ac113b19c35b08092216a09477b0809d9d1a19834a880aba13b19834a8800448fbaa833b648a2a2203092419d604493ab2c34adc604057a99c55a66c50202b11923228e00a44619d442ad002a2203092419d4,
  0xb55cc98d2022a279aa35600834ddc61d9d092ea0321a59808235e14521ed05ead79a43596285da0ea8d202326774d36600878d1426cae643e84009517100cb266aa44e30120e609479da88042ae209479b2c8011cc51851b5112742a6030924095642a8293ee401a0d92282836e4019cb942e6436840094f10086922977416da59f1500834cd86b804434dd453229b51f1500834cd869a48065e903094f5b650b8d2023aa74cc80756ca11a0d202d3ab12f89c6b01275b9a035b5e801233b19c35d5a810293ba9e93c4ad00af1a114f3cd2c3cd8aa46e0121e54b880856ca11a4d7d14245e4401a0d8d94243e8401a4d7d102936e401a0ba3d0a11813b30909b08055e903090f5de0ea8d20232679d5c60309040956a5df1500834cd866c902856c4019cb6d60645e440094f6de4643e84009519b080756c811a0b01194909478dde84514293ee401a0dbc902836a4019cb95e06436840094fb3e33500834d58699d8aa46e0121e572480856ca11a4d75d328308ba180255a33600834d5c6a3d4245e4401a0db454243e8401a4d121b7800cbacdc4012b7808cb6be489a480756ca11a0d012d4518517b512ab50284ec4019cbbc48064e88119cb01277708cbab60804c8a138d6a220d1a5d0b2ea0349a50122fbaa833b64800dd092ea0321a50248074e8a11a0d0540233e4c522257c54245e8401a4d01233ab2c34adc600af5999c55a62c0350284e84019cb03d424564401a0d002ad79a4359628a3d02936e401a0bbc1cca8d2022a6748dd0b2ea0349a534a0e0205561156759328308ba1802010483424f6d2ebb522c520537100664c8055e903090fb2a33600834d5c6bae0ea8d20232670088c748d54de0b48dd0aaee0349a5012123284d7d116202b3729833c6c895c0233e8c522252027162ac33be88011d0328576c914a448055e4e3090d102cf519112b6921028d41a4f2aef001048b45526d1e70388a140d6a224d15c044468e62a67bc4805564e3090dbd40233e4c522258cc8055e8e3090d102d3728893c594044805564e3090d02e0ea8d2023267ab60645e440094f43d42956c401a0d9360645e840094f0088c34a09abaeb0104664ecb83aa912806a3ef0921a50088e3224bac2eda364643ec40095134802a3eec52225201d6609478d2482020e609479da8801046732cb942a993502856c4019cb64c80756c811a0b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 2, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 0, 5, 3, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x1149c90d64e60d64ee10e7b20f72390d64cf0ecd200d64d40d64e50c88f90bc5400a62fa09caf50a62f909c9cb0811da07189b07189a061b2a0564aa0496c7031e5e02e10401914700049a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xd64030d64ac12c5f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 6 51 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1e093935c81215d36b34d78d33d78a1f709333d78b32c71b32c71c133bce133bcd313f89313f8a313f8830bf2f30bf1b2f35862e06452d06522ca1e72b13642ca4b32a62c02967f91dbeea2ca4b229687a2b13702a66e128a82e28a68a29687e2968791dc2bc14c64014c64128a6892034f51c23382708b227090727091a1e09521e095b1e092c2622f7241716263ade15d2aa25d3341dbeeb2708cc1e094a263adc25d2fb24172415d290233c63203f2f22c34021e2ab203f321f71021e08e41dc2be14c6381c3b0a14c6391ba4351a13af1925b01925f71925f61925f51925af1925f41925f31864cb1864df1864ed1608b615d1f9133b2617e74c14c5d514c5da16090615d2ab14c5d3133b04133b05133b03133b00133aff133b01133b02),
      (96, 0x4e357612c6ae48cb4f48cb314df3c346db8b4cf70f12c6b146db834b75f812c6af4a091748cb504a08c649093d48cb3447d2fc46db8844db864570f644db8712c6ad12c6ac433ab7433ab9433ab8423eb4423eb5413a2c4005bf3f3adf3e62ea3de2e63de2ee3de2e53de2e43de7333de7281863b62708be1e093415d35315d3541f708733d78d1f708833d78e1863a433d723133bd5133bd4313f96313f97313f95313c63313c64313c623c05b93b05c62b18e33ae4cb2899c839e4f71864332899cc39e4f81864412708b71e092e2419a415d1f8233f96233f891f706633d78c18643033d722241b4a1925f922b5673835793835783843403843473843462e06462d06543747ca3747cc37476e37477232c72437224937224e3622192708c1),
      (47, 0x4b4a6e5862f34df3ad5770fc4cf7100d63b35770fb4b75f90d63b74a08c749093f47d2fe47d2ff4570f844db884570f944db890d63b244da33433ac0433abf423ec1423ec2423ec04b4a6f56185055ef9354b66b53efd00d643e54b66a53efcf0d64434a08cb49094551189347d2fd523ec1523eb44570ff44db8a0d643d44da34511b9e5025f84fb5664e3577)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x677251685a9467725066587c655489655eea655493655ef464c08464c04b63c07e59d3a862473e5cf37161f5be5a70f759c6e359cff96045495d48095e4bb65f49d05e4bb55d48075cf3745bf6f15a70fa59c6e259cff8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x73f09a6e4a5b73f09b7261f6719a8b7064f76e4b7d7064f66a58ea6f76e46cc5d46e4b886d78006cc5d26bd78f6a58be6a589a6a58c26a58e969c72069d032)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x63c10e63c11063c11663c12363c12196b4d195371495517894399594113993c73e92737191d0b9905f9a8f83718e845a81aca581a6f48b693d8b69d181a6f28d687659d4108ceda1801b108cee81801b1982420f8b6be281ac9587e559823eb78b6e298cee80801b1d8cec6a81aca481a6f38b693c8b69d08b6eee82344080319f803d888452c88452c6803d8060453f6045435e4e11801d745e4e0c801d808921d75e4e0b8aab008a9a9b8918955e4e0288f399801d758574f2801d8182421a86744580318a87e574823ec48674c68574f1801d8783737a80318f803d7c84676e84676c83737e82344781ad287f117a8031bc7f117c7d135b7e98dd7d16c77ce4aa79132f7b923c7a924479132e7896eb7798347500d87604cd75011a74046f),
      (96, 0xa3d67d9f57809f5786a85648a8564c69d51e9f5712a3d6719f57079f570f685c36a3d680685c22685c35a3d64b685c2069d517a75b73a3d681a6f813a6f821a3d64ca6f81269d51b5e4e0a5e4c835e4c855e4e00a3eabea3d674a574a7a4f7a0a1db19a3d673a1db16a1db17a1dbe6a3d67fa1dbe1a1dbe3a3d64aa1dbe0a1dbe2a1db72a3d67ea1db6ea1db6fa3d649a1db6d69d51aa1da0aa3d672a1da05a1da07a2be1ca2bdf8a2bdf7a2be0ea1c3b8a1c3b7a1c3b4a1c3b5a0c0a2a0c0a4a0b8f999c7509f5d3099c7519f5e0e99c74f9f5ca89d449d9d449c9b327f9b327c99c757685c1199c75a9ee07999c75b9c74a499c7589d5de099c7599c74a399c7569b4f0799c7539ad13c99c75498722e973f7a973f7063c11763c11163c112),
      (1, 0x9f5787)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0xc3f0e9c3f0efc3f0ed685c1b685c1d685c30c270efc1f83d6771e8a1db9ea1db9ba1db9cc0be49c0be48c0be4b81995dbfe4ddbfe431aac016685c1c685c2eaac019bef257677211aab70b666c54666c32bd3d62bd3d63bcdaddbcdadebb643aba6b22b998dbb7a7adb81966b7caf5719e1b719e0eb62a44b64be9b62a47b64becb62a45b64bea819abeb64be8b62a46b64beb9439a394114a9439a494114b9439a2941149819af0941147803753941148b5598fb55990b416e2b416e3b30406b30407b2049cb105518e84528e84517d1afab0efa57d1af9af9afaae182bae182cad8131ac849a75013bab846e64c12464c122aab6d0a9b806a9b807)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb0efa47d1d72dae7a493c878927372d9c57cd9c57b91d0efb55e6c91d0f0d87091d7bf5cd7bf5b719e18719e08719dd8719dd0719dd1719dcd719dcf719dd7719e17719e07d570ead6f0f17063c16e4c626e4c68d570f0d1f81d6e4d727063bfcfda4dcfda4acfda4bcd9738cd972bcc995fd4e4dfd4e433d2c0186e4c66d2c01bd3f2596e4d6f70644dd2b70d6a6c9570644ccd9737cd9729b5556bb55571cec71d6e4c636e4c6cd0d586d1f81ecec715cec717d0d585cfda06cec716cd9736cd9728ccac96cca6e7cb67f8cb66eccca6f6cb687f6cc63bc93178c93d6e6e4c6e6e4d84c93179c93d6fca739dca7306c93d74c866a26cc636c7ec83c6ac90c6a6e6c5694ac569dd6a6c8769d09fc49e1cc49e10c49e1ac49e0cc49e19c49e0b),
      (29, 0xdf9817df97b7df97b6df97ee99c88b9c749e99c88d6e4c4a99c88e9c74a199c88c72745bbb638592738cdad31edad31fb55eb4b55eb5def550927393dde22bdde22ab557d7b557d8dc6625dbf279cfda29cfda287d1b0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0xe19816e197ece19743e19815e197ebe1981be197f7f053d5f053d63e64bbef67d0edd99cedd99b2b19073ae4cf2419f7eee0fae19819e197f235c804eddaabe19818e197f12ca2002ca4c42967f72966eb2ca4c029687714c63c26233f263b10ec4ca3ec4ca526232b263afeeb739ceaec58263af2e9737d14c6372b13cc2967f624174be86145e4aef6e4a8c2e36949e369dce4a8c0e758d5e6d442e5ec6ce4aef5e4a8c1e36948e369db6a6c6de2b922e1981ae197f5e097a3e097a5e097a4e09772e09773c0bce2c0bcf7c0bcf2e097982b140a241771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x511bf4f2a81ff1be2de6d3c7e6c725e6d038)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 5, 3, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1926
