module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1006

private def images : List Nat := [
  0x124811aee82ead0120811aec74eab1298401ac875671129c401ac8836b3202366512a93ce30127671aa2441ab202767312aa44e39add5bc4c961002aae0dbccc971002a448a95c0f6a046129c401a68836f57592c2026612a91121c6012aa646f3bc48a9540f6a046bbd0dac85151006bbc8a9540d8204600ace2327489d2b339020120c54af564e2a202e61228f202346592e9ac672026c75930aac6755a2c2026233aa965a6a202261228f6522a202e61224f121c6012ea64675ab510b484f51006339020120c54ad5a3c8a95c0d8204600acc22a7479e296566a20226122cf320801298f8ceb732080129967c675550c012251795b7848403510b695f699d568bc456d1007584034115595b27404034917595b45580243cd12b692320801298fb4675341420128e6267775c04654479c548012b07313699c6b8d9a57a28a100d2b222f50a660119501248129f6a44edbd40464c478bd4800af0321b493cab802f2309aa451e504102349b6aacaf04102349b5bacaf8198400a8853ef362a7640a20351e54c48ca5c0f9284612a06012cc72675128c0231d19a6b7049c6122f06957533040229138bed472490adc0b6c8c234802450977c54c9aa36409e0351a5348024508fbc54cb248c8cc0bab8c26248e9d40bbc0c2339020128c54e379a48eadc0b6c0c234880121546be36039446567748cf19a48eb540b6c0c203aca2327548cf1b2a34409e0349a5348801214da3e368a48c9d40bbb8c21cee9ab1ca200d0121c6012ca6467512a06012ac74d3700acc22a32a3ce98a48cb4c0bab8c215c0674c954c58aa998400ac853e3315804654d34add08aaf4409e0349a50508ab458f38d330248e9d40b6c0c202a34409e0349a534c0465051bbd487248cacc11b28461580464cc9aadd05caed81aa2011c90248c8cc0bab8c2128c0231d68a675339020124c546f534080121526be9601102532d599e2f011025329699e2f340801214d93e966ae17accc971002b540464c478bd4801a8a122f2695f112a06012ec726756ae4fbd4c9810023304022916a3e500390234255595b714080339955a676140803398baa676059845466f38d35050c244a0f69577048c2441d7695753304022911b3e920584675513595b09c48aa5c0f6a0466bd12bd051510065098401a7075ea98198400aa853ef3011c6122b2836eb7c50dbd053510068bc8aa5c0d92046509c401ab2836e905c468350b2be5403d0dac851510060448a9540f6a04615c06754899c58a9898401ab072ee96448aa5c0f92046a0248119ae85d65b098401a7072ea903c8a9540d820460098401a7072ea914c0665091bbd48,
  0x33a48102ec22a359a48c8dc0bab8c2149c401aed82d351418401ab772d333310201293545f704eca2323548cef132060127672575129c6012b164d37129c6012766453593c02450878d94c350801214db3e3371a6c202e812a914c48c9dc0fa2846122ae302ea23233122ee302aa23233154803398b9a63604a06122ef695750550233a13595b735c024508f8cd4c154c023a134adb70458454eaf38d3735840229138bdb4354024488fbc54c3584022911a3db2158c0231d19a5750544675d13595b005d847566b48cf1350801298fb45330554464e3748cef35c02550919a58e15c068548b4cdcc74c8c4d411b284698ace202a8341ab0448ab4d8f38d3515406758899c58a0248cb4dc35d60614c04658c9aadd099a8c202e8129f1154068588b9a5cca9acc20268129f101aac20268129f1041c6122b7695733310201293546ef13206012b67266b121860129253ef1129c6012b6646691226e302ea23291122ae3026a232d171aac2026812ad1012b030aea449ed0126e30aaa442ed3414400a92435f77b512bd4455c0c07c48aa5c099b0c220237a326233969409f7a49a0341657b5148dc455c8c08cc8a7dc09ab0c29d48c8dc095b8c20126e30aea441b5121860125053eb793c8aa5c098b0c20122c30aea43a931214401ace656711218401ad072eb30124811aee8556d1214401a8e64ef1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0xe093e0e093f0e09420e09410e09440e09450db50d0b5bc10b5bc30db4380c18720b5bc40521a204be8f0abdb805219d03289905219103289a03289b03289d03289c05213f05213004be900328d704be930328d805213a05212c0981f801025301025508019a0518620521a80710e1062ab305185b03289e05214605213704be910328d90200c2010256000ab5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1c73791ed45a1dd3011c738222599e122ad3122ad2122aeb122aea122ae911a571104bba0c15590c15560c155521a5f8206835104b990c12c00c12bf0c12d20c12d10c12d01f6f931ed4521dd2fd1c73ae0b5b5d1418121b165811a49f1ab199192cb511a1b00c1554182f2011a2d70c151d11a59c10299811a58f1029a10c155310298c179cce11a47c179cc610299d1029a3179cba10299f11a2c3179cc111a153161cc7161cc81514dd1514d111a2b50c151c11a5851429de11a56a102a06139f0c139ef61198c01198ba104c0d102a88104c0f102a8a11986e119867123f610dbf690dbf650fecd80b5bcc0b43a10fecec0b5bce0b43a312350812351212351111993511992f104c10102a8b0c18a80c18c60c18c50fecdb0b5bcf0b43a4),
      (26, 0x11a47a104bb826ca1311a14d11a4a311a4a711a49b253abf206836104b9424a68520678c104b9611a1b411a1b711a1ad123c31123c30123c4d123c4c123c4b1c73ad1ed45b1dd2ff1c73af235b59)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3cd4e54ad2d83add604ad2da49cd9b21a5ce38c73438c73333c68733c6861b16541ab1a4192cc6182f18481f4b481f4c481f4a4739f642c6c141d4fd41d4f917b3c3179e4446e14645ae59179e3944e0ab161c9115146b43ae5242c6c041d4fc162fbb139ef9403ec540421b3fdfe73fdf963fdf953d3aae3eb66e3eb01f3addde3ade5f3adcec3d3a753cdf253b50cc3cdf243cdf9d3add7f3b50cb3add803add1239b56a39ab3338d0b338d04938d048373a2a33cfbc33d05433cfba33d05336901436904336901735dbf835c3ca35dbf935c3cc33cfb935c3cb34cfc534cfc633cfbb2a69be32298031ecf12a69bb30b06f2a69b92a69b82fdc822ec8402d84122c8465074f2d0732c12b69192a651229a89928d95228d92a27836c000ac9),
      (8, 0x49d14726c98b253ac23fd55f3fd55e24a6773ade473adcd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x35db8c55f8220b5b7b35db813ade1b0b5b7a33c95b38cb5838cb5735db8a54704a0b5b7c3cd9dc5154f25375f95154ef5375f75154ee3add3c5154f133c95d38cb5b526fcf5154eb3fdd69505e62505de43adda73b56113fdd683b560f505e613b560e505de33b56103adda638cd49505cee38cd3f38cd3e3b55e4505ced4ed61b4ed60d4fd5d34fd5ca38cd3d4ed5e310291910291a10291d10291c102925102928104bfe102a77104bff102a78104c02102a7b104c01102a7a4debbc0b5c020b43e00fecda0b5c030b43e10fecee0b5c060b43e44ce2580b5c050b43e3104c03102a7c104c04102a7d4b63600b5c070b43e50fecdc0b5c080b43e60b5bee0b43c00b5bef0b43c10b5bf20b43c40b5bf10b43c30b5bf30b43c50b5bf40b43c6),
      (60, 0x403ec33fdbab104b59403ec261f50a104b5a3eb67960efce104b5d3eb66c3ade1e104b5c3cd9dd3fdbaa3cd9db3fdba83fdba93fdba75f77105ef8255870f95d787a56de1d0b5ba85cf6cc5bf7085870fd5a782556de1c0b5baa3add3d3ade1c3add3e3ade1d3adcb10b5ba939b56938cb6438cb6339b57759ef96104b6433c95e38cb5d33c95c38cb5a38cb5c38cb59526fd0526fce5870ff57750a56de1e0b5bab3cd9da3fdba60b5b7835db8955f8230b5b79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0x6e1e786e1e766e1e936e1e9525212925212225217325217b3cd3b736a8a63cd3b66fe4bc67a96c1de7cf6fe4bb67a9731de7d06a334436a8f46a338e6e1eee6e1eea2521f52521f06da15a6da1e16da15d62b44a67a96f62b44f25212725211f2521702521796c463e6b541d6c45d76b53b16c45d66b53b06a33436a338d68a1f22521ed68a11468a12469b43f69b44636aee967afb367afc236af8668a17667afb46691fa651e73651e906691c225212525211c25216d2521776399f60e14a9123be56399f80e14aa1c61196399f70e14ad1c60fa6399f50e14ac122650669219651ee80c12992521eb0c12356411fc0c12366399f00e14af62b44e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7f8eda7224537f8ed38007ca8007c87011eb7f8ed17fad087f8ed87e8a837e8a9d7e8aab7e8a8e7e8a847e8a9e7d459d3cd37a7d45b46a4f4336c7306e11b43cd3963cd3953cd37d3cd37c3ce8a26a4f307c53966a4f426a4f4e36cb4133c59b6d9b7733c5b46d987533c59d6d98803cd2e33cd2e27c53926a4f416a4f4d33c54f68984136cd233cd3fa7bc60c79d42d7bc63d33c60968983a79d05c7a46fa79d05b6691f76691f678459178458f7845906691bf6691be6691bd6511b06511b2723ba5723ba4723ba9723ba877533677533577534177534073cfcd73c98572245572245472245d72245c76246a76246866921066920f7011ed7011ec7011f97011f871a46071a45f7553df74e55773d05a72210572210471a1097011c17011c0),
      (45, 0x830b32830b2f830b37830b3a82313c82108282313982107f82314382108782314682108a830b46830b4382315382108f82315082108c820fe6820fe3820feb820fee820ff3820ff0822e78822e76822e7d822e7f822e97822e9581cdbf81cdc581cdc781cdc181cdc081cdc68007ad8007ab8007b78007b97fad037f8ed27fad097f8ed97fad0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x86873a8687398585ad84062e84063084059e84059f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x870aeb870b11870738870788)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x8e0ee88e2d178d87a78e0ee08e0ee58e0ee68fa6498e2d158e2d168d8ab18d8ab38d8ab08d87b48d87b68d87b38a11478a114a8a11488a114b8a11498c1af08a39a38bb7538a39a48a39a2898d47898d49898d4c898d4e898d4b898c5b898c5d898c60898c62898c5f88b76b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x910d54910d59910d5e910d52910c55910c5a900ad9900af8900b20900ac490076f900793)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xc15170c15ae0c1545991ef71199260c18b011991f982e510c18a20c18be92e92797e795968aca968acb0c186c0c186b95cf7095b435900d89948d8f938d960c185f0c185892e41a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0xb3498eb247dbb19466b19469b0b45b42ceae41de4ead366faec14141de06afeceaaeba76aeba73ad3020aca17e42cead41de2aab2679aaacc0aaacc4a99f4e38d1e6a8417138d1daa61e34a7e824a61e36a5eb15a45c0ba443e9a36cf5a26f5aa36cf4a36cf3a26f59a26f5ba26fada1d0caa04e87a031d0a010c69de84d9fe4bd9ea8679c678a9de8739c52e89be9392783d32783cf9a84e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x910ef3b58f22b48f5c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 5, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0xbacb8cc23aba33cbfa33cbf98fa65b33cbd733cbd6c1d17cc1d17dc1d174c1d175c0441bbf306cbf306d33ce8ab99d42bd481a33ce88be2e56be2e58bd483f33ce52bd483ebce755bbb891baa97ebaa981b99d32b664a3b8b9c5b8b9f3b664a2b6649192e92692e928b7e378b6647592e92eb66378b66427b66375b6642692e92a)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1006
