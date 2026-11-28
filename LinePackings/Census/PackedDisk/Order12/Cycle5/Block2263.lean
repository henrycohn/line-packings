module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2263

private def images : List Nat := [
  0x5dea66c2440090f11815bb9719a4ad1181783973aa4ad11815839769a4ad11813ab9768a4ad008cda224b2be361a66e5d6e0341a5011d3532c33c6881c6cc4cea0339651ce2e5d6e0321a5008d4522c57c66c12a8c011c99da061a6ac8cec0229e712250019cbad984b49a2818144288e019d0122456de8a1008e91a09badb4951a2818164288e0119412a477de085009011a55bb5e8a0910019cbbcd8400910019cbacd8403a6c011478d102049a2818144288e100cc41153b45f403e8a3c660231231cd2e5d6e0341a590910019cbad98483aac011479d90230816a21b38bcab3004a711919d537bc9a2818144288e8d1e2b21523008cb3a6c011478d1020184d84aef2ad357de8a3c660231237c6ca3cea023123a4977341c34b080a2acc011c34ce065da66aba040090d5d666bba040090d01857742655d52cadd669c1c81008c008d02224daddea5091601191a4dc65090c011d3b5606342cc1009375148652e6200537410ab40d20090dabd44920d40094fbc58440950200d7955cc01186b3a0a122551008881a4f536b68190e10095b4d8a934b05dea03392344ae2818145308e200d612a9163e48200cc12ad37468871a0c10093b514841a140094f959844095201a0da5dc4511920090fa5e063224e100958598abd192011477c10201182a494e32217bca14121477b080a4a16121477b080011c2a315032257bc914129878b880300925090d83e961009271a0d42eb60090e91a0a232d501186aba0a12257a4916129878b880942e2718144288c92286508178388cbc915341c35b080755209b0903095674d20b30903095485aa2718124288c44a86508178388c44ae6508158388c84ae6408157308a10090619d242eb6ada13339834a88020053332d1526aebc255339834a88084a86408177308a9dab1339834a8801b9305d6e0349a51b26e4d6e0341651ba705d6e0321a5856f3339834a88004c95732c34ae0614116019cbacd84b01c26115032254040d7122456be8a7020261152322960509712a477b60885256121477b080981c2611503229604053019cbaa58404a14121477b080001c26115032254130114115599df605613339834a8800448f552e33b648a8a0a300924598eac2e2718124288cba246508158388c80a4a300944598eb42a2718124288ca2246508178388c04493652c34adc60405533ac55a66ca4246408177308a0484f452e569e2abc246408157308a12988200d7a4a0e0124c408d4559d0101c822a9034acc00a465119043ad400a4c4115033ad41220a300979518e00a0a300924518e042a2718124288c02246508158388c04246408157308a,
  0x819d20090dbd14441a120094fbd18412a88200d7941cc83566ada440090f83566bca840090f33a6c10091b514812ac801a0da49c465a66200557410a012066284f9511601a0440953732d4742ac011479d90212ac8200cda4a0ea2236129879b880011c65090d84a961224a30091a598e451e6508179408c61013bd52f89c6b75aa62004d8490ab3e8a3c660231238beca3cea0231231008834a8fb3570a5e4a3be20231231009271a1443577add73341c34b0803d22a7de40121a53da2a7d240121a5ba1e6508159408cbbaa62004d8490ab3234011477c9028090a300979518e5c2a66de440090f5c2e66ca840090fbd24a3be2023123b19cc10091a49488a1e2b51523008c6008650917849f49090a30091a598e03093552e33c5e8b3aa62004d8490a341d20090dbd1445ba66bd6040090d5ba66ada040090d5baa6bc2440090d819cc10093b514801852742a55dd2cb3266200557410aac1669d9c81008c0185075a655d52cbc966ac1c81008caba665de040090d7da8a3c660231230184e51195b4d31008c861157849f4142ea300924518e95da2818144288eb10136552f89c6b951a6408178388a35a120090dabd44322560094fa4584551f7122456c0c041a4e100978558ab1a0c1009375148b1a080094f95184bb266200557410a60082a4950321f745236129879b88045db534a035b8804baa09b09030956532d3011c34d606359d00090dac94414116019cb9d18414910019cbad984aa1a6b4a0a1008eba1e2951503008ca21e6508179408c63aa6200578490a73276011478d10275a6c011478d102951f6121478b080a49e2b21503008c70086ac24a121b7ba1a6aca0a1008eba1e2a49503008cbb220a288e30912bc9e2a21503008c03893342e35d5a8028923090fa5db03004e942aa2313795d75341c34b0800185623a6b8552c0185023aab95d2c3004e85a6a23135a49a6408178388a95da6408158388a65e34011477c90265a34011477c902b3220a288e30912bd573341c34b0803004ebc26a231350184e511978553380916019cbacd8463a76011478d10203a626115032296bc975341c34b0805008e11a13adda803089b466f38d7530814921b68bcab5008e11a13b55a85b6a6bc2440090f30814921b1bbcab11817941a9aacaf]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 4, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 6, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 6, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 0, 6, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 0, 6, 4, 0, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 4, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x151b22151b1b151b1f151b200a198314cf6f14b42613cc061263670a198811d1e511ba8310caea0f63730c1a7b0e969a0e96980e96970e96990e969b0d1d7d0d1d7b0d1d790d1d7a0c1a7d0b9d5d0b9d630b9d600b9d5b0a19870954cc088a9707df200675c1050d3c04d0570383d20382cf0283b401048d00013d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x26513026517a2637161cb2801bde8c2324b0250d111bdeec244fa51bdeed1bdeee1cb27e1bdeeb2324b120d2b220d2b322bd8321506d20d2b11fc6d21caa951ee0fb1d46311bd48b1bd48c1bd48d1bd48e1cb27d1bd48a1a03881982461883f31711581601ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4c64724b71584a69e649f71132cba135d1a234662948f557465a194749d3474a40465a69281dab452d9b44e9ef31c9e235d1a4346621436f3442766d31c9e730cae22e638341644531c9ef30cae32e64082d1b092d19932d17084013423ea7553ea7a33fc5403cd2c43ce76a3ead533ead953db27a392ae73db4233eb10a3db4243cd2be3be7643ada5d393c4938bf6837647a36e794336ddb336b1f336dda336b1e32cba231c9e135d19f35d1a0346648346657336dd8336b1c336dd9336b1d32cba731c9e530cadd30cade2f63a02e6396281e5c2d1d6d2b21d32b21d52b21ce2b21d42b21cd2b21cc2c12ce2c18c42b21cb2b21ca29347229347129347029346c29346e29346d29346f2a98902a988829346b281e5b271eb9271eba271eb7),
      (25, 0x53ca6253c9e630cae852da824164f131c9ee30caeb2e64052d1af72d19712d16c451198f5127ab30cae72e64025098e12d13584f995a3cd2c34ee42d4d4a683ce7633ada10393c3838bf5d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x60de3060de3260de315c3c6e5c3c6f5b40ee5b40ef5b40f05b40f15b440d5b440e59c1e859c1e760dc996cd65760dc9a60dc9b75c46460dc9560dc9660dc9860dc9774d40171dc7e73a8c372507371dc7d70c6cd6fb8676ee0a96d462a60dce460dcc46cd69760dce660dcc660dcc760dce760dcc86b237963448863448e60dcde60dcbf60dcdf60dce160dce260dce060dcc060dcc260dcc16a037f690335688464670fb05c2b285c2b295b39315b39325b393366027b61c0e965478c5f5d9f5f5da164222f6447525f5da263415063415662440061c0ea60dd9f60dda160dda25f5da35f5da45f5da05d41505e3d245d41565c3c6b5b40e95b40ea5a440059c1e65725265824ed57252756238955bb3c55bb3d55bb3f55bb3e55bb40548da5),
      (89, 0x86c7a460de1564222e64475160de1463414e6341546240ce60de0c60de0d60de0e60de1060de1160de135e3d2560de0f85c69d5e3d1f85c6a45c3c705b40f25b40f35a44055a4404843c96813f8183c7735748cb5748af64222c64474f8258cc63414b634151813c54813f827f58de7f58af60dca860dca980d8ed7f59077d915f7e90057d91605c2b2a5b39345b39357c8ffa7b8dce60ddd46548ba60ddd560ddd66b237863448c60ddce60ddcf60ddd160ddd260ddd05c3c6c5b40eb5b40ec5a440c7abb4b794d0b794e6e79311763449160ddb360ddb4785c985c3c6d5b40ed77098160de356cd6d47645ad60de3660de5860de376b237a63448a63449060de2f60de5460de5560de56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x8a47aa893deb88d4d88742b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 6 55 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xaf9980afa7929016cfa23defa23ddbaee6a3adf31aabca9ea23284a23257634486634493ac72e6abcb6960db2fa4719fa130e292415d9643019643009642ff9642fe9642fd9642fb9642fc92415c9020da8d41f0aac1efa99332a8485f8e8a7fa750d6a74c2da750d79c52ad9b898c9a5ab4a6f106a5532d9b89c49a5ab5a471afa3b78f92403b923de39016d2a23df28e8a7da0c3c8a13d27a0c3c99c52919c52ae8e8a7e9f5bc59e6d509df1209c52af9b898a9a5ab699e69592416097bf339642d79642d89642d998223d9642d59642d68e8a288e8a7b8e8a999642ce9642d09642d397bf359642d29642cf9642d19642d4943ed28e89d6953ad3943ed393bb0c924161913d678f20e49020e28f20e58f20e88e8a278d41e48cbb538b3ca0),
      (96, 0xcad0eccacc46a470dcc96aaf924091c8c021bc3cb8bc3cb7bc3c8f5b40c75b40b4924090964202c79b0cc62520c624cbc435b1c43589c43588c524c0c43590c524ebc435d0c524e8c524bfc435cdc4358fc4358dc435ccc4358ec31ac1c234fbc199908f16f8c0baebc0baf1bebf11bebf13a13d28c0baeac0baecc0baf3bebf12bebf14bebf10a232a2bebf19c0baf2bebf1ac0baedbebf15c0baeec0baefc0baf0bebf16bebf17bebf18a130e3bebf0fbebf0dbf3b0ebebf0ebd25e9bd25ecbd25ebbc2beabc2be9bc2be8bd25eabc2be7bc2be6bb2009ba8dfcb9ce6bb9b110b8dad2b7ecaab6403db59ab0b4e65aabca9db376a4abcb6860db30a47187b26661abcb6560db32a471aea3b78e924039923de2b11ad9b12cf860db33b0ef57),
      (96, 0xdb390eda3693d92020d9201fd9201e8742b68742b58742b48742ae8742b08742af8742b28742b18742ac8742adb64162d220e7d741f3d82bf4d8360ad741f2d741f1d6e2c3d5e2cbd1c86fd5e2ca924037cd12e6d5e6e8af997ba23dfda23294634497ac72facbed9acad0ebcacc48a470dbd470c792408ec8c020bc3cbabc3cb9bc3c905b40c85b40b592408d5b43fd5b43f7d3c01e964206d220e359c1f5c648c6c54898c45104d1c870c45102924038cd12e5c450f1af9978a23dfad05918a23291634495d058e6cf6058cad0edcacc49cf604ccf603d92408fc8c022bc2c33bc2c31bc2bec5b39235b39105b390fce2024cc56586547d86547d465478865478292403acd12e7652258af997aa23e04cc5659a23297634498cc565acbed98),
      (38, 0xe7999cee9995ede4b3e55fb0ec4726eb6c6ae1dfade0c725ea7017b6403ce9134de8697ee79991d21714893e25893e1ee6e217e2f38ae55f428932c28932ace4449ae35540e2f37ae1dfd1e0d038e0ca5fdf724cdeecc2b64092ddc024dc2c2edc2c2ddc2c2cdc2c2bdc2c2adc2bebdb3922)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2263
