module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0324

private def images : List Nat := [
  0x308045224fb51b0308045220fa49b71180463a09add728cd840552675d63008d26a2c57d22a820402524ab3ced8204024aeaa3ced100ceb111462a320115490188119d105144049e2441a734902052e4545edb915490188119d1128803524cb452f31002429947c67611006731569a634320402524a8bdb78808cb18557224a3204024a0aa3db7048c2436ef2aeb011006731534c6f40308e4cec33c68a49193b01ca11a153080462911a3ef2308045224fa36f0118047410bab6f21180463a09aaef2308045220f936b61100673153b468830048911d4532d07008cb08d4522501180474115bb64a1180463a15bae483080452214936ee00910b18937328a01193ba84fa220601151a0188119d30008ca18537220a11804639169aeb030048b11d3532b099151b0188119d56de0604ea47246b61153b01c811a15018486ca055deae30048a11d153276b1151a0188119d3a22cf50a4401a0d01848941cbbd58430048a11d65327030048911d453236008ceb209582a4c800ceb105362a88320402524a7ddb06008eb18558224a138c02560c4dd72138c024ecc4d570138c0246cc4cd7511006731554ce366d10205a44544efa80ceb105162a48891969814e30914a008cb18537220a138c024e0c4d5778510205a4453ced80048910d4532ce80048a10d65326e89193a814e309163204024a0a7ddb544942052e4644ef61156a01c811a1389156a0188119d31180463ac99d5703100242992a5a2eb115490188119d1128803510cb49f01100662916a49f0100cca11d25221630048811d2532961180453114b3a70130c0259caa4533049020520453ced11804531d4b453305dea24e2caa467159c405666835697008cb1a0a122556388035670bac69118046425575d68838c0256ec9a46b4d98405222549e784ad56980f409448d98404d26755638d944051e2449a76594405222449e7b5144049e2441a732880152c893e2c059c615668834ab130803524eb452a05a0814ea672cad130803566eba62a138c0256ec9a5701388035670bad2c059845467479c699808eb09503228c1100672ad3646886008eb095032254118046425772e885008eb0a903224c008d0b119242a8e0008ea09503224c0388cb18558224a6da0604ea47246bad9c6046646246b1180474a9782da8b51c6046646246b74a16a980d409449c1d6a980d4094462880152e893cf162880152c893cf13204024a0aa5dae138c025a0ca4d6884902052e453ced859c604ea46246b11006729166523211006621d2542b6008cca124e42a17110067291464af05008ca0a4e32217100ceb220c22a55008ceb119042a54,
  0xb4544051e2449a7408045524fb3606b308034e2eaac69b3880356706ac69019d69905162a8823233a814e3091601196998557220a22a37a0188119d3011d6a984d8224a9c58405926755639c5840552675d63bc544051e2449a700910b90d25328e23233b014e30914b38c024eac8a46bbd144049e2441a78204025eaa93ced22a9790188119d1011d3b984d8228a23133b01ca11a1501191b98557224a1008a920d583acc22ad1a0188119d320048a2991b4dc6019d5b905162a48bb60604ea47246bbd5c6046646246b92880156e8834ef9288015e886bcf192880156e86bcf1b410204aa453ced00910b10d25328e3288014a8885daf3410204ae4551ed1598605224549e9a1151b0188119d39808cb18557220a49196a01ca11a1331002429967c6753100242994b3e3395a8a1322023927048c24360f2aef531002429947da336008ea98578224a7308015a6aa44e99229650a04019cd92a966090401a0f3080452216a49ae1180463a13b5568138c025a0ca4d2b95a88129e023227800cea905362ac88cd84059267556389193b014e309144cd8405a22551e7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x2c67e07c8080631ea0507410485a000876e03468102c67b010d94008769)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xa2e7d099f85081474081475)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xba50b0ca4e00ba503)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xee1090dd35a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x1e2aa11aef561db4050ca4cc1aef571c66e81bd0f11aedc118e7e018e7da18e7de1933ce18e7df17b2d516d331158edf1484c502c58713e34112d33c12d33812d32f11c58b10c3f70fc5850fc586)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x22a2582112e3201e811f9301)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x18e7312b681727e1162c686f2b68142aaaf602c67f064e940631e800876a264cfc29cc2028e31e27e112264b29264b49259e30259e2e24be9424be960631e723979a23979900876b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 5, 2, 0, 1, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x2e1a722d67b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0x3b242e3a18023a17ba0ba5fd0ba5d90ba5fe0ba5b33a180d0ba5ef0ba5f03a17d50ba5c20ca5a83b24353a18003a17b80ba5f50ba5cc0ba5f60ba5b00ba5ea0ba5eb39a01c3715e837166137161938966e3716553715fb099f880814dc0814d80814da0814d90814db0814dd0814de0814df0814e0360b123508f4350af73406333392273286193188f33001062f8b132f8b18)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x4d4b464095ba4d473144cd324c2dd34c2dd444cd0644cd0543c5b54bd3944ab4fe49a35449a35342a3aa489f2f489f2d07c819472c14472c37463b820ba5c40ba5c5463b810ba5b50ba5b64117ab0814f20814f345468244cb2f43c5b042c8303ecc22411a224095b93f980f3d13ae3ecc1c0819293d13b03c62c108192a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x43c59e4bd3796d56c84bd3746c25836c259a6a653f4be8346a65484bd37b6b56ac4bd3766a652a4be82f6a652c4be8316a65324bd378683479581ddb563ee1626499696e73683549563ed4696c56581df24be833682b156521e7581dda563eea62649867e7f96524b366ab4566ab47651fb7531bcf6430cc63a2eb531bdf52b7ac62649b61e7f35f25dd60a99260a9945f20424e93045e134952b9b25d1a765c014d5b83605a9ea34e8d8b47362147362e12d33912d33a12d32b12d32c11c59211c5935634d0581ddd563ee212d33b57d33e59bee9563ed557d33f581df312d33759c2bb54a2f7581ddc563eeb12d32e57d33454bade563ed25542d654c1de50a434531be052b7af11c58911c58a50bb9252b7ae513ca650c1f54f9f774e8d8a),
      (56, 0x3a1d253a1cfc1e2a9f4095e46a64814bd3584546bb6a64536fc5ef4095a672add272adf13a1cde1db4063a1cb3711f9f3f980407c92f07c9303a1cb57124730ba5b90ba5ba0815020815033a1a2a0ba5c04546bc6a63c76fc5f04095a73f9805701bf83c633008192b701bf93c633108192c3a1d273a1d283a1cfe3a1cff6fc5ed6fc5ee4095e24095e16e16323a1cb808191c6e16333c636508191d6a658c4be8326a65cd6a6594)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x3a1d293a1d007522ad4095e32112e02112e174159674151e201e7f7306147306151f92ff1f9300)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x24bb8d2597bd25980524bb8c2597bb2598033a1cbc23961b84299c23961a24bb81472c11472c34834c2281ccf528e2c582481981ccf47c4f35259a22259a2c259a2b81c81929cf4724bb822597ab3f980d24bb942597bc25980424bb932597b92598013b24303a18053a17bd3b3b8d28e31380e3f37f37b53a180f3b3b8580e47e3a17d728e2b17f32c83b24373a18043a17bc3b3b947c4c1b7c4c1d7e284d7dac117dac1239a00e3b241b3a17ab3b3b827c4c217c4c23264b483b3b817c4f477bc31e7915a37a18027a18037915a47a18007a18017915a27915b67a180d7a180e7915b7259cbd37161b259cbc259cb7259cb9259cba259cbb259cb6259cb47915de7915df3508e2350aec239656780e9d7681062f88e22f88e8770106768118),
      (18, 0x3f980024bb8524bb843a1cbb712471824cf57c4f362597d72597d63a1a2c7c4f3429cc2229cc2325980f25980e3a1a2229cc213f9802)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (95, 0x4095a290b2c890b2e23a1cb4711f9e3f98016a647e8be8193a1cb67124729162c58be8219162b18be8163a1a2b8be81d4095a43f980390b7b56a63f391631390b7c48be8188ae4d84095df3a1cba3a1cb93a1cb78fa99f8e67d18ae4db8d431e6c200e6c20253ecf47472c12472c35834c233ecf362b6821834f473ecf352b68ae834c213ecf342b681d44cb483ecc233ecc214095b73f980e8ca84d3ecc1d3ecc1b8ca85d8be8aa8ae4d63b242f3a18033a17bb3b3b8c6264d82b68187f37c43a180e3b3b842b68193a17d62b68167f32e23b24363a18013a17b93b3b936264d62b68aa7e285d7dac347dac3539a02589afd137161a89a99c6264db88e7d187299f86a47186a472869f9e3508e8350af2858e9d7701182f8aec2f8af2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 5 19 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x4095a324a43024a42f4095de3a1cbd842fd124a41b4095b624a43724a436371656)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x2e1a732e1a74969230951232948616948615931de092c59c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 8, 7, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xaf1b77b4459bb1cf4eb1cf42aed396b24b41b1cf30b368a2b24730b1cf43b0c5b4aa91b4a36477aed37cad4d04ac4f42ab9881ab9880af1881aed37aaf1876ac4f43af1b78ab9b77ad4d31ac4f4eaf1877a8c730a9cd31a9cd04aed395ad4b1fa9ccf0ac4f30ab9877ab9876ab9875aa91b3a9cb42a9cb1fa8cb41a791e5a511e5a611b3a611b4a515d39e4fcca3655ca4d3e29e4984a3655aa4e9559791f19e45f7a36588a2c5f79e46b9a36561a2c5ec9791b1a11221a01d26a01cfd9f9d269e4fcd9dd3409dd3419e49859dd3359dd3369cc5909cc58f9cc5919791b099bba899bba999bba499bba59811f69811f79b91f89b91f99b91ec9b91ed98120f9812109aa46a99a45c99a45d9aa46899a45499a4559811bd9811be9811bf9791b2),
      (10, 0xb3537cb3537db35395b35396b3537ab0c59daf1880b4459daf1875b445b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 8, 7, 5, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 7, 5, 2, 0, 1, 0, 1, 0] 8 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xb4459cb69de0b539b29b9215)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 1, 0, 1, 0] 9 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0324
