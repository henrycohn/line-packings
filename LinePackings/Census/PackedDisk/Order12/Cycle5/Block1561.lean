module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1561

private def images : List Nat := [
  0x301d6230498d152101103388b9d994201cc128d1bd11212004b2a513be8d01048559d13cd9550a97448056c0ce20257650495b8d0302121208d7d156102163388b4cd94101123408d5d5d601048a494d3bed112004a2a513beed010485518f3c6d312a8c01113b38d040954958056c0ce008ce231138d95490914858055b8cc00954448056c0ce00912850055b8cc1225001955b388c1224a01217a30ce00906239559d99190806b410b2b68f40806a494d2bed101a0e230499d95400912228cf8d1960262c9d06033965000d01208d7c9540114271992bc2a9008ce511138b297300488488d5ddd52004a730d34d617100d25208f8d1960118e11955bc11210088848cd5ddd5100c85508f8d9931008a448cf6de152004a658d14cdd5008069410b2b68f018029220f2b6ab100d04488d7d1560008e3404b6c9141214c01257ab8d01228a012179b0ce01154121d76c8d095d4220290719891490a01217ab0ce12acc01113ab8d0301d68544b2b51234248009d7a288c1225001957ab88ca35e8bc8a03416340a55858055b8cc102164488d3bd54101125508f3c5960288e11a976c112700d0b4c8b1a59450048b508f3c593019d6230498d15210154448cf2b61613006522cf2c693bb5e8ac8a0341630388a30ad56a2130284623ad54cd9112004532933c6cf1480442ad13be8d01251650035b8c8035e8ac8a034163000d074c8b1a5940184a712134b2d5128069228d2bef123002a2acf3c66934002922cf2b6ab801d63484b2b5140388a30a176a255bbe286d0a034963011d0119576c914742cc010d3a284801046b31534c68f120069428b2b6ef1280644acd2be91800d27548b1a596b3e286d0a03496350804b31133c68f01048341975d5d30088c339135d617008d0239554cd9600804a29113be4d0180483a491aead2024a12195b40ce40a4a01217a30ceb4d6eac0a0121a70090a012159b0ce659c620292409512014c75849ac0d201046741574d59350a8c01113b38d0019c412a14bc90d0094c01113ab8d02014c11a57ab91081a48009d7a288c40a5001955b388c2028c11953b39100104a658d14cdd510106239559d9911020623113bd14f01a08009d59288c00910019559b88c000c2229d28d189ab570bc8a0121e7011c6509979229120194128cfbc910301d01208dbc9541010a230d19d9d501046639554ced110208228cfbd1930094433913ada0d031c620292409510124a00995820ce000ce230498d152001a89c0a0339632014271992bc2a9201c650997922912018a309d7922152018e11955bc11220046639554ced1001cc010d192848001e86c8a034163,
  0x308089520f2b6eb1181095d0b2b68fa0082522f06c9e7a0900512ee9b22774ecc010d1a284850082a22d06c9e71100aa59113be4da0900512ce9b2271510a012179b0ce34a08009d7a288c1491001957ab88cab970bc8a0121a7342c8009d59288c0114e11a56ac10d019c222a90bc98954ae2202907198980086ac9c86dd6363aa6202d240951b09005128e9b2273424040aeca29e512a4041aaeb41a501182322d2ac1cb1290091a8ebc1a53424040a8cb29e512a8041a4eb41a5011ca30a16a224d50900612d0aba677560c010d3b2848008c4b29927d229008c4629d48da69300509590e5d5a5100ca4524c8dde5232c050a90921e79a476ab96401a0d00904332149d9cb50082b21927d227742e62019440953bc1726d0a0121e703a04128d3bd10daa473bb96401a0d01a02229d2bd18901850239574d59381a40712aab312300082a21506c9e7009005128e9b22730812742cd2aea930810756cd2ae691181044acb2b68f74ed5340056a04a50082a22f06c9e7b4dd5340056a04a0114261ad0aba69008c462ad27d229855d7348056a04a00082522906c9e795e90120055b8cc008c4a2af06c9e911008b428f3b66b40a54558078b08e2020e530479d914201d6530478d112201cc558478d11220196550477c9100088c81a495bad420297548476c10e40a57550078b08e20154958476c10e20193758c35d608019d01208dbc95461006b3a8b1a671011963384bac112a0912558078b08e5008ca58477c9107008cb50c35ce0800912550078b08e01142819cdbcaa995d74819c81008c71006b418b1a6b3011d01194dbc91475a0620194409537008c858c35d648008d0239499d99430048849c55d6cc100d0449457de8c1008a922076d2ce02a92120056c0ce65142202d2819c975a8c010d192848011d63404b6c914201d3659433c68881a55758034b08ab1a13750034b08a15110019579b88c038c222ad28d18960804b39493ce9101a13750034b08aabae754d858a0402380262ad13cea9bc96372607ab080012121194d7d11601046b398b4ce91040c2229d49d98975e06201944095381804b3a491aead041c4128d3bd10d01048349cd5de150184a232134d5d703a8c010d19284820156732071a6b250804a32493c6ef2015664dc71a6b0a2ad2120056c0ce552cc010499b8d001046a324b4c6ef0104862acf3c6930104854acd3be9103a93340056a04a008064428b2b64fb3a93340056a04a01046532934c6cf83ad5348056a04a0088a332134d5d70080442a513be8d001d3340056a04a0104892a8d3bef112006942cb2b68f50ad4448056c0ce40a92858055b8cc,
  0x14915858055b8cc30810b55cd2ae693081285dcd2aea9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 3, 1, 0, 3, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 1, 3, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 1, 3, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 3, 1, 0, 3, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 3, 1, 0, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 3, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 3, 1, 0, 3, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (45, 0x259aee12ccb2898635c4b320424759e11c09c88bd86043cb761fe520102eaa07f94783ca6ac1d849f0e493986f513037a79a1bd3cc0d1dfa866494c074fea18ca660bb27005865842b07fe14032e09c1c2049db5c239a121075d307e9c983b93b41a9b1a0c998a05ddfb82a157c120ab408039c03c02081938640b9a68044a0101e58a80936f8020058008043)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x31a6ed988f558c2e3ee60f72a2fed6417b2c28ba1a585cd4f72da7e116bd7d4b3058a5805052bc7c595a13a4abcb6e55e6232a4cf294d96ec85ec3052759e28cea414394049fa6ac4edea2276f5193b51209daf864ed7c4269ef60bf685499ec742c5a1524f21a12dd79052d3e64a996124f2700ad29988e8f9048bc1223a3e48b16c948d7be245496c221dfb8e74b2c85ec2a37710a21f9b810bd8588290bc308ffc17ed92900f7c47edfac3e36a81564bc89e14107b0ab43c855f1d81c20e74bc464af983257c8192be18eb512c73a59838f6161bb8840ddc42c6dbcec2e55fd16fbb68b16eb069ee9c34f7501aa86c0b957f069ee9e33db3919286b0c42518611ffa2fdb7e17edfa8bf0f1c5cabfc2df76c162dfa8b16df858878e2b75f51567e10a553dc5004ae278505),
      (68, 0x4159aaa059404f4c99c8019e5258c8092c640873ceea7f75b007e7e083f1ac0615d360fc96c3f0a1b1f5538c208d6030ae9c3e19aa9e99388f4ca3c7bdd543d329012c6590f331ae4b1965258d771d03ff0e85d3678cd913b8cc51cf3634ecc9da758a7f3a07fe9d0ba70e79b7c6b99642be6761ae6404e5c9c472e4ce38b3119c596dce099d86f1d4a378ea49bc7520dc092c6e049f36809c93b7a909da8924ed3cb361e0493b5f14bd4f925ce9f335faf21a990d0af5b865b497934db541a3bf58ce9b226694362c0282194159cc907383257cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0x88165b46c756236b3a519128c8b838945c1c522a095d1390be89c85e43e86ba1f43611014fe87d0d64346962140b15090058838724)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x2494b2d24ceeaa64d0954bb6baa1217d24a598a7d4e353269a14675294aa894a55ea5276a25295512c9daf8c4d3ea752aa242957a8d4abd44a553cb52aa24a957a914aa798a553cd52aa262914d0946782aa2c7c84c7885285cdc08a9f824553935001ff8e74c4064af9a3257c9192be20c95f186ee21c9f784b4fbc25263c4393dee9e3557ce4ebbeaa73890c64a1ae9b0eac17edd626b57f533eeda98f10b4c788425d79d92cee5495f1f74a01c4a1f5f250faf9a92531049eafe21f5f390faf9487d7c843ebe62494bc5239bb687d7cb48e70ca40f04d20782c8fbc13481e0923ef0551f78368e0724)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (74, 0x18b7d4ebebd5662def63049f25824fea3257ca192be2b11890d86b5909b2ce9612d9cb052c2982962a8e12f2481e0db0275257d7812bf12535f5dfaaf449cceb2cb6bcca0141c979115d74c45ec2abbf5b05cfae9aa1217974ec2cb9c6b028cea4a955f189da896a557c7361eab2955f114aaf86a557c55c5e0aae2f0516e782422f6165b642f1151ac16b065c3257ce5a2afe0c95f1d67efaaafd7ce593ba7a75df515faf8eb1dac819286c2c3dd3d35abf8b0f750587ba72bf43615cb59094038a43ebe321f5f110faf8e87d7c556aa25a1f5f0d597aac903c1547de09240f051563a92aa032e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x7b6f573db5f45ea7be6e0563c6e6e89bd1d819abd4d0f3d1ee79e9a4bcaef15e0eb44f1c56370f835bc1d695b9ba80eef62677b5103bbd8a1abd4ccd5ea657699cb3a76ed598150aec717b75e90fb8a344dc0bd14ea75c8698163b9160a9c8b050e45826722c12ba76ed9981480cc0aa1743910ba1c801cfa50ee7d2686e6eff369dcfdb0eca8e55dcd732cdbb951219c8a226e45111722887b914431c8a214e38a2c71468fb87c4f9c0b12ce05ee96ffb09b79d925bbebc4dcdd6a6e6e91b6fdd7db4ee7cd95e776c3b27b5f49c1abd4c6d65d4f6af5313520acda605b0d2359667e434b3f21999f90ceceb0f1689269b3f21a19f90cad0b35967e43533abe1d9b90c8cc09dd65687232b438997133ccad0e3656870b260a319024fec8127e64093eb2049f18f0baec6070e),
      (31, 0x3eabbe1f862f5021954801adfbeb3509fedf3ed5ea677e1790bf0c5e202499afb48dc7da46cc00d70df59a86ff6fa07f583bb57a991f55f20facd977e17913f6b259f862f2fc30a17da46f3eb3661f25406f82fb77bccf3bb4ce5dedbcd2f6d455)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0xfc309f7c17eb33ac27df86140f82fd7)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1561
