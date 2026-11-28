module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0261

private def images : List Nat := [
  0x70050322855cd8ca4c8a881e811a234d66c7808a3c469ac98f0114712240228d1a31c022848919b5838023118e5263494040a38d34956d9522453c0d408c0119446492fac2156a24f128803008a3090e6ce9104a2453c0d408c25500461a337204a6008e34eb04100e6526a19e28a4844019514bda674002412b25308062a9190cef409d4019848c948141c033093a29103028e24d235b4d07008c14e8a440409289549ded9b81030aad2ad287c55498984018d09004823e8a60914011468cd8e01282448cd5c1c24280461a75741541100664d317894c011c64d61212a80230c99ba147020614da55a40aa0912315b071a0c10088a3e4b95050301ae4aca91c6b372c06696237ce8c480cb28a883008c93e2b14100228d59b1c24028a24a277b6487aa911308033d11552626100614146011d34d5a40394c9d0678a048800ce2566c532862004a93e293398201111ac96285006711336298e310025523348a009209579dab63aa454c11408d31c53572c066964d7a29112880309c83008ca466b01982011117c9606188012a4f8a6938914f03502332b322a207a0460105261aab4c5e09c48a781a811a333d1ed508044808c408ce9d60a0118233913ac1402484662234729429008c3468e4284c011c69d608730c4009519d52e34002412b2531f21d2296180453854019848c948009c0330919290014806611f0520049091032eae60914019c48c98a4c4749adc60119149e757b04022c0e1308aa1d33855e39452c3008a654c40094f8cd281400451ab263880509103566e6090e200ca9560d40a40228d1a31c40484881975731025008c34eae83e27955aa100890114233113aba001200451a33638ce6080444ab058910019c49d18a012823310b9ba0023046721758484a400d02566e632862004a7c66912904019938d1f178e934b0c022942a008c3266e8090a3008e8cead13906011919d5601280461933740805184864e347900c119c85d612121c401951ac9b58351278944018026208a91df584a0d451e251006019820110f9c16078e514b0c0228106a24f12880301862004a7c669a4a2453c0d408c40310234173abc0031002535f14900a3090e6ce91ab2645440f408c0120c0231f19ae8c9915103d023019322a207a04601052522ad3be201020824de76ac008914f03502300826291479e33201461220f6d66d93d1488944018001100662d317a04e3008c9562b,
  0x100612a486d60e6100aa444f920c601048929f1a3040219d362634510023326e5d608a466f3b5420112011888929f1a300a209103566e6004622a4c4c68e752702012d58ce01208ca28ef940061119153eb241802732b02ae48011423410d7ca80010488197373000208d0435f25180283aa82b64a018445490dac1c02004881973730041299441df28100a11a086be54000046240b7184000184025cb19e9389dea68048280c2411528bdb5010061220f6ae602410232a547350291804642af5808a408ce8cead1224a201eca44e022a4813e1569c734c68c7808a39840a3913695713080e822ad2ae623020e655255ca0241006551f26c004408ce9aead50904019938d1f3a448a781a8118488008a3564c730ce2004a956297a4748cd86011401208032a2f936558914f03502345237d66c3008a0008811a0b6cde201a0824dedaacc013984ac5335b0047185382ea95008811a136d5e220208555e76cc023288884db578004408ce8ae6d331c201111ac96230250755255b6a0249027c16d3d4485100f64e27331c2011138d1740124813e0b69c544008a3466c73da79560a10089121c601192ac56f48e558b0c022a80249028adaf3d0485100f64e277b4f1ac942011227408032933a34488180463eb358046a28936be290114e30a2dacd2048df19b0c022802430807ae7138880a411379dab5090c2022eacce0611023426babc061288ca4d317d633229e06a046abda89444a200c022986145d59a5b17a29312880349ed4522251006008d4512326bd348cc8a781a811800249027c16d380485100f64e27011c23410dac954881c614da55a400038c28b4ab480502224a3be8c14808512913bdaa0508c9b869819c0a1a13115a850a608209579dab150104126f3b560881c614da55a4009115160d2e30012122062adcc71a8023051929002194243233a38043284863e349d60d74d6649002aca2453c0d408c0111c66512b9c2540204682cad7c0ce011829d14858db3ac120238ec9988012a8f8a6069004823e8a63a60818556956948d73aba20230e4049548b069719426008e326b09190e1008a9c68d7c9b0aacc92004e330402223592dd4040c29b4ab4b9862004aa466910206755854cd424024a256277b44a9008c3468e44802a30d02a5ea33a80230519290893d548898401a4204106aacad7a2af54a2261006]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x219d8010ceb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x301ef80643bb0b2684854027824981a124c0e08026903c3dfc1801380a914a048acc81856600a4a6a02912a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0xba1eb45d0edc2d07ba960339cae2186570efc2a089414c75e0a687cc5020e92785b41340304944fb84a27dd240d7d91c2bb88a22664271c52098420dc2f0c7cb4e82e0f261db0508ed81b47a4dba3b40f71cac790dc44dc42060e35044619053e0b4d44062578215003c169a810b83aa05a6a1a2d3501150a9f8a4d6d44c04d82502471181a488c0d2042060c1e29460e87a70603e843055281b9149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x1408304a0418082212a28105fa0884a504424e5020be4110942088498a0416c5020b728105aa088488a0416882212141109016031c90211b87f0f613e85379ed635ce64baa7971293cb8991dd1c78ea52ae1231763992eb048c594e64bae1231450918a3048c4e0e01b366e00813600189a8aed8944fd8681a71240eac909c744be611e3e5a5f1706c199e0ae4c9030e3d26da31b2e00e563746e226c21044825139b9849704526dfc2936fd2f9847048c5a45c1a0012316d0918b50f49b6c2462b629361c1b889a894091420063a100318)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (88, 0x64894eb1878cd8a3cfaa1292f4d9846a6d04a542732ec21b8b5fafee2f128f182f004bf3fda5e251dae9371536824cb82ead2513ef9289f85443710b753fc5a34f1288782968d2cca12933509498a84e665642eccb21763590bb22c85d952215eeb10a5750949aabc55707cb334ac65a455bfcb26054cd53025ca760801cacaa2443bc51a05228d03b92513929289c9c94722ca4434d442248a211249448146a129294d9845a78f019387e8088449b44224c221123910891e9b41230920a905911b82482a69815344b2a01a51270d26a08a910eef47017784011502008ae8d028f4681dc228b12d1458888a2c45451623228b11d1458908a2c420926088493049109a1a393f7a442685a183d310805b81004d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0xe558df67255eb8dc509368244e01ca76f05e1374a55510680c8833f8520e5da20cff11067f28834004419f4a20cfa91067beda0e876c06ccb584ed1ac276ad5834867255db4a3031a0b144ce4abc66c66926d047d96617a883409441a04220d00d1067e08833f1441a02220cfcd1067e88833e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (90, 0x216b1ace371384da090b74a559f862eafc314f7e189e3f0c591f86284fc31366c06ce3603669ac276d0808c78341b0c16173e06b34f0185b07f37d726d0479e21a94fc317165985f3f0c5c9f862f0fc316c7e18a5bf0c565f862b4fc313e7e189d26cc2218a8054fb09bf2513f71206d412215ea8d028d25139c8a4dbe8526df22936f84d9843be425551a0518f712137b88613d075d53661189b41285fb00dafd803182efb6bf40355fa0052e935e136824a4a27e0240d7d2442bd91a0520e81a8e2513933acd43c8a5710eb350e79179d3acd429e21a8ceb350c759a85bacd419d66a10eb3507759a84bacd415d66a08eb350313013588c0d191a051cee29437714a23b8a515d8509eeb34897415353980a49cc0526230332)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x149b7dc94a4f07cb36e3b5f0399b8eb8e5644a60fbcd114c0b2513ef109c5a9425260a12934169a7e0b4d3f45a69f42d34fb169a7c8b4d3e0526b682935b3149ad94b8a51e5c5282ee294a9694280b4d2185a690e2d3484169a428b4d20c5a6904481d58149b7e1144468d458772b1b14562f10c812ad651181718847790255baa6333a228241114c08902956ae0bb02409571276f6f92949f494e6764661781634070b1a00858cfb02c67da964f6b90255b2593d9c2c67c5114c054b27ae47c68b63e34531f1a308f8d0ec744c8a3a26803b5eb689251bc6dde523108ff124a3a8b453dc45049e2298191252975c175644928e22d14f4a12932509ccc450f0142c89321644960b2245059122c0aa0d7124a3902a83544504922298130e11a407954b03ca9b2187eee164d07),
      (19, 0xf966a26d06c1357c801cac72aae172622980e4a27ed2138c2c94a4f64a527f2529400918bb848c5982462ce123147149b0d8a4d868526c324a2738)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x98105f4c0845b38f5d1f8629cfc3141671eb9bf0c5282006386a11be5e1e85524477446068e910eee488776a443bc28cc7c3204aba54c668445301a8a9cf9204ab9a2a740445301286b81d124a36a1ae07c45302a801dab400ed49f07664f00ede7605eb3802cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 5 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x1e1f494f15ada613e6c80b8cca824c74a9147)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xbc0ae35e059f6f02cc988155dc322cbe145a070a2ca7661ef1c28ae55e058faf02aa97815c4bc0b3dd80cf3ac067976033cab3240160c4a7af0278f781383c00ffde007fe6fe14f3593abcbe92ed5ec6f46cc3d217813c6bb10755702f3ea001b55430a1ba07ea550c28aa8612f543099aa184c550c26abe748d5c0bc4ae05e7564e996e61f15593a64ac9d335c4402ea8614f6e0ce5b68132da8044ea001a35000d9aa1851d50c296a861495430a6b019e6d80cf32a601d9570be2b407a655c2f8ea860e55300edac9d30564e986cc900b5f3a45ae05f254003d2a86125652b74aa1849d88adcec0678f6033c6a8007755c2fa6a860e35300f9b011715808b86a845755422bcaa115dd508af6be47e95c0beaac9201d6c9512b24809570bebaa116b54c03eea001e75000fa),
      (24, 0xbc0b1fde059f2f02cc78e2dbaac9d5dd987b66f02c7b78167ac68805d50c2a2a8615354309eaa184fd50c282b274c5593a63c28b1861459cef02b8b8b153ec58ac1e14572ef02c81781555)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x759a7bea4a495d669edae1a87da85f16e0a0177050081e29480f14a4ed8bce7305ad4eb3481da88d13acd201d668ffb10b4cd885a5ec42d3752732db10aecd70d406c82b376414b1982d7bd49cc86c42baf5c34f5ac2c4ccc16bd65ce8c700409d80204bc01023600812700408b801f89c00fc1b6036634e4b17a9398ad3930b3f0c5c34e4c37a9291bd392c6bf0c55b4e4c3580200dc010056ac3cbb525257a72593d49cc969c9883003f617f0a56d20022600801b00400f802009c010045fc29571c5b6f7d254d759a803acd3ff4e4c51a72596d4949269c9655d669fda40038d09357688a50b424d5b9c0ed3759a443acd22b424d5f730eebb68131db4096f3e02b39c0ac8cd95d3e60b5cdd668fceb347dcc16c065ce89f220077930a63ca07c0e4c29a9d64675910045),
      (14, 0x3527317971a75d90568660a7b3525238fc3154cb8d31eec277b525259a93993cb8d3dec82b331c5b6d982d6b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0xb01458580a17e0853a1602948b014e0580a6ce0854096029378216f7c10ad8e085c56f8551b7c2b3dbe1560de8ad76f855177c2b3bbe155fde8a806f453b37a2b1bbd15afdf0a886f855137c2b39be155bde8a85ef456d37c2a85be159ade8adfef457037a2b6bbd1552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x38a1429c30a14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 0, 0, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x72c8b5b9017d7c600fb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x39f2221cc9111)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x3b2975fd60b6eea0063f48be13a22cf1cf9111)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x1f85930fb32c27d56623e4510bf12906f7116b76c03efda17d7ea2d90f49425799ea67be689be42ee7f114817846e0cb42555df1661ee0172f44d197a22d13db032f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0261
