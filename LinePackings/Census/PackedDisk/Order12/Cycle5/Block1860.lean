module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1860

private def images : List Nat := [
  0x114c159d4920d05300415e909190f2394c05616408d2231d30595581848028041564e8190d1010653892bd191b518a71e6201209002043284eac90dac1c69aee02312301848259d2a29911024643090bd14f0104a35992821d500948240d4b31d3849c6aaee023123b41c69aea023123041c69aea023123bc68f500876c902010c274ee86c175120c0856c463a6b1a60e92ee401a8da46d3609474b8809c554110176a0ce9b0041594e81914446d360947ab8806455411017920ceb30041514e819129d98a71ea20120900a06a91d25dd2c81880756c253269128c092284742ed5088065aa68393364d54110177a0d0902867dda2444ab65a91500877c90248dcc85ea401a4b48dcc856c401a4b202ae9a98919e362026c8aac919df464c041594e8191400984a99ca9a6f0120806514683ad30110292a86836efa8dcc826e401a4b150c08224463aebb82758918919dea15c80549067329104c462598e8215470af3a00cb4c58480ad5700cb4cd84058462518e8215281ad5708099b08aa22d1609479b880a2aef900876c102532f1a00877c902a32f1500877c902a4acf509078b080b3291500877c902010c274d885c2d5a4ad1609474b880010c2831c85cad5bcaab71a034b0802026ca99c91aef0942973100d7a04a71ad3600898d142120c084ac463aab651d6310138204a71ad58004b6c90441ad09004d7d14440ad2800cd5d5c481a574004d7d1445500415a4c719107540435a0c5091273216310159204a00984a19ca4ced000984748ca4d617010c2751885c2d381a96708134b08a7540435e0c50912120c08524463aeb128c045a847424d202ce609533c688202cca09513be4833840856c45224d010c2732885c2d340ad4518128b08e1208054a86732d101102a314684acf0110292a86742ed408c092a84742ed102069110e6de8a011cc32856ac11281ad2708154b08a0304625a8e8215291840a3a04522cd5300415a8e81912019d0220569b15422802652c8819d3038043560c50912128044524c71a178184093ac45228d1200654a907119601848241d2a299610246411507d2cc83a56310156a04a0104a331d4922161010491a0a6d2ce008c08224463aab8380435e4c509142315604dd4408d0922f0a004d3bd440104a359cc922155500415e4c719105300415e8e81912019d022052ab1560304625e8e82152028041564c71910120c085e4463aab34002756c8511931400645e4e611541200655e507119450880b4906732911208055e4673291102ca440c46524f758043560c5091200944640c8a59d3128c045e847424d010c26514883ad3008805490673291,
  0x8dd52110156a0ce701849a6aab44e39d6173100d7a04a8cdd6310156a04a726d3600878d142726b3600878d942ab80435e0c5091281840936e45228f0120e32855bc90d408c093684742eb71840856c45224d301029360ab51e5102069350eb55650120e32856ac90d408c085e4463aab638041595091914032043284ebc914202ce9a586855630194264088a59d35088064ec683aa9202ca64dc2452272028ab4582449e79d629600877d9420104655a926a1f165880726a69416301142a4ee86be27bc552110156a0ce8da69600835d5c6b4d541100f6a0d0a4552110176a0ce01142a46e86c9e70126c8aac919df4ab004159509190f64d561100fa20d0012aeb9a091adb26ca06aaee023923bc1c69aea023123acd561100f6a0d048e0e92ee401a8d2026c8d94919df4ace173100d7a04a9c5d5310176a04ab0dcc826a401a4bb4c041514e8190dab88064ec242a2765404159509190f44942b3e8023227702b3b88cb2b608702f5808cb2b6482394c05a14408d248e50a356401acfb3a153100d9204a9b229b00877d142742a9600879d942aba69600878d94240a969100d5c0ce1028a440cf2b657010c2855c86caeb302548308b1a5d650ad4618134b8908540435e4c5090f65804151509190f010c293a086d2ebab2e9811c35c8c0202ac71a091aef2b42553100d7a04a81aeb9004d7d10441aed9004f8d14491a8d4004f8d94443d42b468023267b31d3310158204a1200655e907119310288938cd2ae1781ad5708134b08a5500415e4e8190d83a55310176a04a93606aaee023923b3a13310156a04a659d3310158204a73215310179204a2015363ac71a6b0201519b2c71a6ae23154059d2408d075480b26625322783a573100da204ab3229a00877c942b3a69600878d142010d0151977a15265880aa666839630104a359d26a21550a97618134b89064c80ba6a6839630104a33a146a25771ad5608138a8881011491a0d2aeee64c80a46e2429e793502a3ee022a279b2a9700835de06302548308b1a5d785c80726a25326701142b4d887d22743d42a46e0232677548064ec242a2740ad4518119b08e12006552d071193202cc518517d112010c2831c8a4aeb2018e518538d9142028c518567c91040a92518178b08e85dc69aea023123b3080726a6941630119632853ab910019d6220538b154008d0221559b996b4102936a0229e794102a36e0229e70114264dc8a5a27a598a71e620120985880726a25326734802856ca611c975880a2662532272020e32855bc90d201d632853ac10d611d3059558184865080946e2429e744942a3ee02322785902936a0229e7,
  0xaa671600877d942408c0936e4742ab408c0856c463a6b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x51a60028d3020abc040429c584d3850218df410c6e107ea5e00b4e7025eb2211538b06c3c10431aac1fa9a20fd4e9072eb382e37dc15780a0d8da20641b582e37e015780c0abc0704870e0243d5c10a71e074f4603282e0157e4008c762038d460169ee8042ab00007a80002e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (38, 0x577c462a4dbd14d7e10a2257438608021d4f010f4f709fb2cc38608419dbf01347f40973f2036a980134e0309a71788752fc48abac17539e11c3c2888e8c843a9da21d4d3102a7106d53b8121ea41f75f70f026f077400431a7a81c2a100daa18863515835a87619c3c20c6f5885d3fbc2c18ba158267)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x55e7693366bc99b3602c21112584c912c26409613224a103724879e91c3d7c9121ae4890e42387a791c3d80157b0610c6d222e9598431a80157b1045d2c722e9750d6d4d08c43aa45d2c8055ec20431b4c86e26010c6a1055ec50c98f8c64c7cc32690222210c90dc4c4218d3e3263e821718c02af61c83c4e441e2731610918b49b08809420404a111fd56c0df4ed46fa7643ec5db1f62ec0f626b47b13543d89af1e63448b49b4c7597ee3b63a81db21a8c6c0b07597f039c6881c31d48e1a30c70d1882d26cd1be7f30df3fac5842ca37d39a1b50b10b49bc4218d9002e8b20863468b49bd064c7bc3263e11ada978d0862805d27a2d26eb0863648cd4878218d1c2d26ef1931ef8c98f8864d1f831b0371874b38431a305eb3c02e49721693750637ac831bd662c2174),
      (13, 0xabcea0863689356abc218d360abcef266d651336c0899b60844420e266d658431a6899b3ce4cd9ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x28099413c6c689e36304e8770)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x13363acbc1e5a45d3232cf7f0967bf9cb3dfe037d3d22e9a7d170d280b3dfca59efe62cf7f796d7ff431c2165a50bb2cf7f0167bf8cb3dfda58b6342bb56b95a89a8aa74f254aafe299d1914ce8c4a463da518b24)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x33b207967bda8b3ded26f0ade3711e299d9388cec99c6da24431767d0c9a5acd8c05e6be0e334f6c499d8bb0d4c92c69ed8b34f6c41a7b628d1c40866e73433b26519b9cd4cae9366070c83038631910a78c7d97262dc1b3038649856a3864d2f06070c12fb0e097d87101fa50a5f61bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (48, 0x41e42b20f215d15de6a89738944791ca1fcd7d0dc95285eddd42f87f2138be90790aa8298da40b21da05938d0032d28164ab414c6ca0590f102c9c880196a3fb2559fbcd7cfaba24134e0f3b63761d6dc7cf5df5a7445e03e67a49cef4dcf707d27adf9d3cb9ba1e214f0ef90aa77c8563968659c72018ed8dda75b7233968651d11784e3900a73bd383841c29cb4330e3900e708386)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x13182aa9637634c60d025d75c92ca310956d054a305124af489264eba92bda648e40f247206d23903a91c81c3e67a2241ce651f8b6c134e1e472399107848883c2428d3e9f460994a305a511826548b170a46099422c5b211626b88b170b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x586387ac3404d61a03eb9c5c85c2b122d7498567aefeb5d2325c2b3eacf5df167aefab740a359ebbf2cf5e016ca468b652385b291e2d748cd67af70b3d7b359ebda2cf5ed567af6cb3d7b75ae918acf5e685c9168b4d46059ebccacf5e6d65a69eb0c72a58681fac34f25638bccb0c72558681c2c34f1d5d43b0afb43e57da222af555157bf18abe11e574c4b2b51ed89ab5ceace9e451b897aaf554d57bf16a11a9c5523232a9191552a868a9542b09a422aa39d294ed134a6630109a420a97c60d48d2cea3713120f09e9078a1d3e363c9f1d884f8ec127c75d9441faca20fda50565027cc68141593e9f3190509580a829bb53e7b02a0a6ec4f9ec12829bc13e7b12a0a6ef4f9ec52829bb93e7afa9bee564f78f4a7bc84937dcb09d78434e792b26fb64534e19299c014),
      (67, 0x33958996ba4c44d5ae85ae91ba5d5ef586e32cc371976179a2b05cfa19af09ab5d23561b8cc30bccf557aaa4abdf8855efc53334ef1968e18cb470965a385ad748d992aaa2c9554d65309d2dce3e992aa94c9554e5c2b13ad7498d90ee70b5d23a5c2b40b0dc6998ee2c6b740a5633551b15e04cfaaeceb5d2646278d52d748ed2eaf6ec371a761b8d4b0bcd1182e7d2c0f87d5ae91caffc4a085c63897574620f1429078a197dc22abd8fd45ec7eaaf63f4d79a4609757be5dedf32cfac4174d5bebbddf65dedf3ad748bd67d616ba6ae5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x686558b3f45e5a14e24cfb715)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x6cb002b60d348b6dfead2f4985d35752cf5dc967af4cd2f49748e41cb5f4e29ad8b5ed5113c6a889db54e65daa732cd4ed716a76b834edb39a5e934d16610)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (33, 0xe947297475272cf571dbce4a6e7739b4f98bd27cf5c1cde208e563247271e7b939165c6e13ce3709d70f181b898b1133802ae1e2a43630193819519bfe8f26762eb6e6cb7b7365f9bfe8f0dbc93a6f3927377b9a8cec992dcd97b32ba5136f24cdb4e43c6a6495)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (20, 0x7879b4181c31c1fa502eff16908635683f53841fd3d00463b20a38fd3b98bd9dbe760ec6f4208635603f5380c7d3ceebda330a38fcbab275028e79463e9e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x69ef667fb192c092e4a03ad3ef969718063b2bfd8af0d3db186a64977f701e3fb80f41fa4fefee08a07e93ebfb8181fba70afcc5aa7dac39be96a81f2d202f6dc407cb47dbc7310df07a7a0fd4df07f4f33db6965f07a78f45a5e79de253dfb76dedb4b4f516ed07ea6f03fa795e394d2f516f07a2d08bcef0e5e5dbaaf1ca6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 1, 0, 0, 3, 0, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x167bf7cb3dfc4576c54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 1, 0, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 5, 1, 0, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 5, 1, 0, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1860
