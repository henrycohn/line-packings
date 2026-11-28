module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0056

private def images : List Nat := [
  0x138c0821b25104033910934ab30804732714a846011c89c1aa1100643a135b0ce1020c5cd240104682a6f4b04a0111283cec51040931f149806101cc5c524008c0721b051142202487c1a6010c262a327a048011d09b4ea010c2929f06a0041218a944ef01046532514b800201865b9020104654a0f4b0044094c8c9c60080643a0d2ac04309507cda812080839b359800001422a0c0010465324f4c40430948941ae2004862a513be6c2022f5a4678004a2192c938c40094c7ca2989192028c243e60230465220e328409b5317941030a6e6aca9038c29c5ab2a5820110683a6b31002532127a40e30a6c82ca9030c29c5cb2a54e2026c82467100ce229898c8c2011128bdab6115203846824c20111093dab11006629338be1348d8e510069c5236394401802339102b64a3100263a334ae003388262a48800482194c9b846011d04cd6d89193028c243c44019cc5cd3130804441f26adec202715a467100ce2218a9422c2026f5a4671008c3216e9c18e202715a467930808bd6919c0e2022c5a467030808bd6919e245480c119c91180463a335a04401948941ed300482394c8cc06121c49b22a008ce4120a932445400c119c98224a13c066960e930c8009453080443a506ac0201106839ab1180463a514ac460119193d2b31002639528a4c400991549e91180484dc95b5f389d8a4900211006549317b4c4009d064d2b8aa4d1010671046011d064d6811006521928bd40230523220f7008c3404892c440198a74d31008ce2310a9444401910549ed3080474d106ac44019526452f530809c5c919c46011127416d1180474d914acd30088e53229148c072190594500188862a4f14c0623948835639b60e41804010464496d7c480929f169c699448a030467248092a2c79c6948e6b839a60100430a0e935690104644a0b6bc480189262a2f120c0835d3596512300a3090f8cc8c028c243dd3010465220d010c2839b35a5932380a30911340405219279402611f33c52b01046449706bcce00893532296488a038468244072266834ab8490a13c06694d00088e53269010c2732135a4041190a849af01046449d05b4482018a74a270110283d7369c0440a0a749a7,
  0x4801a0a7c98420193119105b80411a4a7c1a840806829f2610402290683a6c1008c41a505b800230c2821ea300487126c8a840341449312e1008a81a6e4b00201a0a6bd24338028317349002011487c1a6201d250a2869806129d09b4a850804921f06998e012065c9020104662a327a00073566200480104a71a706a000011865b90201046541f36a0480120e6cd660180273171490002384a444ec00806429f0611f283542200c800804439b159800735023008a00886821b27a94c101d23c4a82019230a087a80412a2e4cda67aa71408c0230046384a444f300906229927c006111d05cda871010628f340800238c26a22a6100e9a8f14084022a466c12e008c4921b05b840222065ba6c011d0129133b18a101d23c4a810106229927c142601122c4ee0104c719709200620a0e5cd2c008c4521f26c00430a2c4cd6e00040628ef2a006209d25c52c2300e9a8f140804309924c56e00886441b37a804129d04cda61008a341b34b802311106cd6e00904339736c0040398a3c50202840640ef2a00002d243b040008c4649315b8c0111c85c1b200082629313bc40311cc5cd31308107112c92846021448b26e0184e221526c044029066c26e008c4639335c040329102b66e71012309a88a8002094c3c52e500828b0f34b84402a466c12e008c48b1335b844022065ba6c01046521f26c0001010a2bcec000041190e5b004121869b970000406a0af3a8043098e4cd7000886429b07c804129c64c1b22018e129113cc04129864ba7001142649313bc40228ce6cd31008c4439b35c440220cc5c5f2000c2231315b804509cc4ccf112980448b13b880730464497001844721706c8041198a4c5f200944321b07c880509cc4ccf101882731734c400101483bcad0104642a127b0043098a7ca0820048331d28a8c40098e8cd68]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2240 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2241 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (90, 0x1a8a90e67721cceea399dcc733bb0354cb069bd4399df0733c00e677d1ccf020d4ce04eac909d5961ccf10399e24733c10e67831babd00d4a381a6f88bd39117a73c2f4e485e9cf83533e17a75a2f4eb86a5d98d4bb406a5220d4574645910bd3c1189e0e2f4f085e9e18b11591622b42b3abc2a578834cc0141d940d45584ae1c8793fe0eca5c1e50001aa6809d5ec06997e0d45544ae1f0765331052bc1aa1241aa67834ded11bd8c1d8bd0414ae86a82106a6741e3d703c7af0762ee0d4fe21921203242485ce8a06a51e152bcc2459f824537051d6c123eec203d9828a1207a5360a284c1aa6b828eb7048a9e07037c086be810d800191dc0323bc024638048c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2242 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 1, 0, 1, 0] 8 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x2094a23f1d24782790e80d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2243 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 1, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2244 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2245 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0xaad62159ba22b1fa84642988c853955aba2ab56c52a8048ce5f142b9c2339804f09049815e1289ce2434504673088ad1f90c242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2246 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x8c6c616465f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2247 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (9, 0x185f802f0cca4636548c6c891909d2ed5ea4672d8b4c0a169813)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2248 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x231b484642a88c6d0918d9d319f885a6214b4c31969862)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2249 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2250 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 2, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xce6c01947fc3397c8672f98ce8451949d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2251 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 6, 5, 2, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2252 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2253 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 6, 5, 2, 0, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2254 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x231b244636588c6c9918d97231b32a44e308c6cd118d9b231b1e463641246a91ecd3f5125e04642688c85011909b232142464289327bda64f7c508e629232293661225dcb84d99149772dd2ee5a25dcb323396e9fa9008ce5a119cb84918489c6cc538d97a6caee4cb65e996cc52ee5da5dcba4a57464672ed2457722126f4424e08849c52042b2408574424e490216510939a4085a4424e89021611093e238e3c4709ae8c204118407a2c7e044250e8620051094421880242649a82c625058c51b88364014164636348c6c5118d8e3710187f18dcfe31c1fc6013e02507c04e0f65739e0e843b8a186e2b34e84a09d09463a128a74250ce84a11cd2a2382d28705a54e0b4b1b89dd36630e6b0878d61109a408a),
      (9, 0x26cc234bba3aa673e14ce7d271b30532200a644088c6cc29138d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2255 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0x2c152c231b4a4636988c6d1118da3231b4eb055f88c8561190ad2321504642a48c857200ba7231b3c46367d005d2918d9c541a444642bc8c8582b874a4e36484673148ce63119cc3233988ac329d005932a93be233990802c908ce63aa0a5d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2256 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2257 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 5, 2, 0, 1, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x5c111ac370e18a5c9b14b974e3664b81fa18eb7bb0d9d1629feac53ff186ce82f98196051ecbe606d78162ae812a5d0256b82238e84a39d09445b931ab40565640572c80af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2258 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2259 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 5, 2, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x861f110c3e2a187c6430f8e861f210c3e4a187fd430ffc861ffd0c4003207ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2260 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 1, 0, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2261 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 1, 0] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2262 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2263 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2264 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2265 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2266 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2267 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2268 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xcf034d98069b2830b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2269 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x343089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2270 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x6f89e4f41d25cc528bcc0786c96a2f16735df777bb316b7280acebc491d0ce7ba19cd7309e4e6078dca0323880756f83c6e02d45be528b770ba6505eadb01d5a40323480566c85ead6c491a803c348034)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2271 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2024bdbfc5387e0a70fa25edf2064bd80c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2272 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x107034e08069c0830b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2273 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2274 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2275 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x5549dca50a7752c78ea00734fdede9fa3e34e51ce7ef6dd363dea508b53f7b867e8f9d21db9a38373448136874b9d072109fbdc93c7b96788fb4ec0e69c071f362bc662665cd82ab9ae1a132c2fa621c7cbf0b285348527aa125ad45cac98494aa4d277a9e4a5d2488ba49052c51e26123843ec6f4698c2a4d147a9e2f63f42af0b8a550913690a20d45c3e9628623ed0c7b96157794230b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2276 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2b1848d5c078)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2277 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (72, 0xba3bd16aaa1a5b1dedd1c28b555412dae1ae8d45daaa84b8b4859b2bc73163ee5dc38cad2c5867a97257ef645ea5c33daf8ebd930cf54df2c7bc33db318546b1520be35bfcc5484989ce6a308f8c61edec33d4f84549b044ee600ccbbfc82f7cb202b59ee5f2c7eba477b27aa1a5aef45e934ebcd8f7277aa6ef523c88ba08bd8fb602ec6be45446f46e8c2a3f147aa22f6405d2f868a550b72a86a5b4f343e9668623e70c7b86e3785dbb0d0b6340b6aaa0ad2d02d9c986b2d5cb222e72c5572d80a11af91895cd09e3797dd6b3da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2278 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x75534edf327fd272c764842f40984d41151a822375043ef3ef64c8bdafccbc4b95523e9b46ee4e685c68f7a30f6df15473e11749c1d1a6ff2126da966df5dcdbcd08f754b9ee604ddb52c52d70a24ef6ced59a2d938a7b0c36f5eedceb70bed5130da823134d97de97427d1e4c5a1bb3b3d8cc6730d7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2279 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0056
