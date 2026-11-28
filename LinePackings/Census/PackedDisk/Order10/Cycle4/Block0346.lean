module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0346

private def images : List Nat := [
  0x8612a0d7a5424300684de55080c41a257cc06112089adaf2018a119f382406810489bdab010cc1222f92c04130c89ae0f100c874da55c404128ce8a66d000076a880120023119193d2b01150121d369dc24400664d65100cc221f382c460118e4ae7011006521ed84cc81020e6957331002649e98ac4c3024e495707c9a78a44022d402304884de7300487419359444019107b66b110065412f9b446011d04ae6d3100263a299ac4e30208595b2008cc22a137a4c2011cc82e690008a121d169c440190e8366b01046429af94480120cc5c64f0104642a6d83c0440a0a69df200806221ed82c043098a8a5f312080541e76cc480188a8be4d010464416d9be0e1200664d65128043226d83c061010e69571010483317193c023018e4957050880649277c048301d0595b2010c2731698c848010ce8ae6d010c2649697c002710c85b6512018e508f144802610d04ae6f34040449e56ac482015289ded01102929a77c4044095269df1011cc309724464d79e2a20048708c0941255b440611483be5012150019d3694061020e6956901840441e56ac0c3380454523121d00117361e6d79e2a20048408c0849656bc027188a4c64d30102838ab9b004128ce6ce297184084da55a440511103b66e01840745a55a40230110595af008c0741255b4ce648024c5450120e3096d44d9333804545231280444a0d79dc62025048d6d0304622a4f8a44854806745a50308a119f38244830212595af010c2731699c40a01048835e71200654991795422025049ded548041220d79c065088e8a66d128c0449a57c64d8bd424900650880649278bcce1021369569140064494f694022015049ded010c2649698bdf169e691008b20150119b3725025400674da57c9238b0c022880730c25c91193da78a44022e6f69e291008b03da78a44022c00228466c5c912910011b371e2958e6e3008c0198e00931515cc3400454d2301046531f19a480530467ce09000480116f61d42011126be274c5639b8c023102740045cd8701142638e99c0c01208c7c66b7c5239b0c022880128ce6ce2900046229af8a404119526be298bd239b0c022802019504bda503d238b0c02280048dec3008a,
  0x6ac699bc80346440320a48cef732060115348e6b1a62d200cf0090a238f19b406111d38a56d100c8928af8b1440325148cef011d03096d44d84019d358d310094c240e99bc041298e89d338ac699b48033c488280674da5008c4522717b4091be2b200cd13a08019935940c71804545234c46f9ac80334023111093dab8a46f9ac80334403111093dab1010433a515b402219109adaf7cda78a88012040220cc5ce2f2004a339319b404619d358d3161013508ef44080130d04ae6f30808838ab9b04603a082b64a6c5e79a880120024188a9c5ed8bda79a8801224f69e2a200480118a119f3824c0112124adaf008c8231f19ac02020ce2ae2c02890119b37240c238c25c911349cc0093151580219d358d317100c8186b9218404dc61ae08141c801993594402214c79e33038cc009315140e61804545231410e0117361cc2041cc2a66a0184e22931934081408c3be6b1100a440ed9b8402215269df100086645634bc041214c3c66e7c9a78a8801200f69e2a200480090e0117161c001188a4c5ed8b5e79a880120001208c3be2b001a77a880120041398a49e3250988011f381c04131c64ae122018612a4f8a4c02404a6be69100ca23a299b402520046c5c7200cc1222f92c404188a9c5ed40a0e0117361c40228d07b66930050231699bc403208c7c66b10088339ab9c4001188c5a62f0100a638e34c0001288e3a62d0104c3412b9bc8c02a4e38d302018e309724444a920046c5c70114c1221379c046184a93e296100e9a8678a1c40418a19e6871a0c009335140242806745a50100e628678a040321447c59310088819ab74c48838045cd87019cc00931514c2021c45cd910184c221f382c04028466c5c914948011b171c0a2304884de770086931634c446021447c5930184c2222f92c46041046bd533004e821656c844029067b613008c4742695b44032910795b351012119ed82404028467b609100c8839a55cc04119489c5ed000480198f594022194c93e2910146232698bc022190a9b5f10104c522277cc4802a06795b32014c1221379c04129868a5d30118274e0b49cc02384a936293004e22a698b4047099389d2b100c82324f8ac40220cc9ae2f,
  0x1224a019d1694ce930024c5451200454a277b40e3088c9452b730808264b19c805498e38d300184a23a299b5c60125048d6d81804749235b44a01912695f1648807260b19c06011d048d6d7c4ed9a44022c80828466cdc993ced8a44022c0f1a62c3008a93004838e34ae291ae6e3008c000ed7a44022d311ae6e3008c0104a638e99c00f3b6291008b01046649698be2f1a66c3008a0246b8b8c0230001a5ec3008a12006849656bc480125079dab01048531e78cc4a820046cdc79bced8a44022c02330888be4b1008a419ed84c00228467b60900806429a57c40201a08595af64c807260b19c023388a9a62d010483326b8bdc03418458d3302846232698bc02230c89ae0f00048511e7644006180453d2300806441656bc02228ce8a66d00804441e76ac04119528a5ed1200484de76adc69b0024c5455b4699bc8034404309937c52b0104674dab4c48a0325148cef010d0731634ce4c7180454523010ce64d634c4ce9b0024c5450118e30972445937180454523]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13840 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x70fbb0e16730d81110d529b0cc7b30c5d670b966a0b16680ab28a0a30f409a06d01c7cc09693701c7d101c7d701c7cd01c7ce07d4d701c7d208b29900f17a0856ba07c3790702e9070b3f06b09502419906629e05e93903c7ca0507ca03c7b404de3a045a2203c7cb031a0002f10901c7cf01c7d0024a1901c7d30132fc00f17b00709d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13841 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13842 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (35, 0x19167818e48e10a39b18568710ab7517de4710148013a3c21769c212db8711e3e616c27816606b1582df15454f1014810f85231473351485ca147236131a0010148313a3a41319fb12db791263dd11e3dd116ec110a38510ab6a0e85021014840f85220f330e0e8222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13843 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (52, 0x100eb710102b266a551550df24abae10102a12db8525a53414918f100eb810102d254bdc0e8a6f24abad2410e923cacd234a7a1916771916791b8a1222dd64226ea218568621c1661b8a13212a4b17de4413a3751e6ea016c27720e0641582db2031e41473341fb4341f729214723517de3a1dda221e87cb13a32d1e6ea11dda541d14831ca3a41c19fb1b8a141b0bd01ab1be1473331a731419f109)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13844 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13845 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (16, 0x2c050b284ecc278a8b2bc0a62b47d52adac0226ea32a31c32982072970ed289ac8289ac028450b27824427423426808b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13846 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (12, 0x2fc24401c7d52fca8b00709c2f022d2ec08b2c82342e42072e422d2db0ed2d00a62c8140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13847 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13848 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (34, 0x370c07370abd36c9a036409435966c354fba03c7b003c7af03c7b103c7ae03c7be355b7c03c7bd03c7bf03c7bc354fb303c7bb31c09634d49630f0f530f0f334022231c09403c7c1339a0803c7c003c7c233419932cae2324eb631c0973109df30f0f630008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13849 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x39c1123947c336409538809503c7c33840d23780d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13850 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13851 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13852 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13853 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13854 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0x3a40d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13855 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (4, 0x3b850b3b4b073b42be3af08e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13856 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x466a1d43cb4443cb49448be045aa1f454bf2448be644137443c2f0434bd7434bda42aa50425a3b419a48416a5140c9ba4009c03ff4723f65d73d82e53ead0e3d8b333e63c43d8b3c3d23ed3c9a9f3c5aba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13857 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x4f14964e80964e30f54da06b4d42df4ad4804ca9c24c63c24b82784b45234ad4814a1e4749c5ca4923e6489b8748323648333547854f43cb3f43c2e947037946f095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13858 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13859 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (24, 0x52968c3d8fb73d8fb9565b7f0d894655dd38539d0d55206c54c2da539d33546f34539d34539d36539d385296d65324765296b73d240352725151b32851549d508c345003a34fb29c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13860 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (44, 0x5eacc743cb3843cb3e5f2a5345aa255b0c435dea015ea5d243c2e75e6a4e5dde0342aa4e5d63ee5cea25416a53594c435894ae5c347e3f65d23d82e75bb0403d8b383f6cc73d8b3e3d23ee3c9e033caa01565b7c5a87bd5a87bf5b0c075a87ce42aa4b5a2b7559abae416a555950df5890e957f33458343457f3355774243c9c8056dc57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13861 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (25, 0x3d85640d81153d8fb80d8941634c3462d68e54c2d462d68f0a31b35003a260d6cd4fb29b43cb3043c2e13d82e43d8b3a5ff0b35a87be5a87cd62729961b17a6131e460d6ce60719d5ff0b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13862 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13863 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x6b89436b5d346a96946a1e036683a8659c024914b0695cbd69e4e8695cbe68c3ae686f8967b2a06772a26687d265902b660523659481654891648bda646f0663b312)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13864 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (39, 0x73d69473d69573d6967309dd72c98d5bab9c722a01719cc0719cbe71508a714be66e569a6b894870943770949d70453d6fd6e56ed6a66ccafe6ed6c954cb2e6f0cd36ed6ca6e569d6d8b3162729b62729c6272a062729a62729f6272a26d54d7658a13658eb76cc54f6548c662729d62729e6c3264)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13865 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13866 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13867 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13868 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13869 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x7687c3760a8b7587d57509d074cbf67449cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13870 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (22, 0x7687bc7687bb3d8fb37687bf7687bd3d9b7c7687be7a6b757587d179a9377587d27587cc79606d7587ce5296ba7587d77894d77587cd78317a77729977c3a577729e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13871 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13872 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (5, 0x7be4767b304077c3a377729c7aed0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13873 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (54, 0x830b3a830b3185169d830b3e830b3884acc7830b30830b2e7ed6c9830b45830b40846baf830b49830b4483aa1d830b3f82a3ee825696819a3b7c02d78116767c02da7e206c80dd0d7c02d480568e7c02e47c02e77fa5d27c02e17583a779a0667583a87583a17f00eb79a06577c3a17583a35296ca7583ae7ed6a67583a277729a7c02db79a0647c02df7e206b7c02ec7c02f07dd3747d5c6a7583ac7cd4967c02e9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13874 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13875 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13876 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (37, 0x90cabd90cc07900acd8fd0e98f206454c2db5163758eaea08e02778d9e444fb2928d32358d33348cf4348c71e45003ac8b9cbc8b1ab98aaf068a197477c3a98994aa895ab64fb2a188f26443cb4543c2ec3d82e03d8b2f8870b45a87c35a87d587f1c38742a586b1d08609cf858bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13877 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (41, 0x3d8fb497968c9701100d894555dd3696967654c2d78e967493329152724f96711e9560659243a15003a195c0eb9560669243a79243ae9243a29243a35296a69243a84fb29a7ed6ca43cb3a43c2e43d82e13d8b3094b0b35a87bc94606d5a87cc93de4493de479332929243a49243a5929c669243a991f37f917095)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13878 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13879 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (24, 0x9dd2a299e4039d169699e3ee5003ae8b9cbd9ba4e89caf899c5c0277c3a89954b08b9cbe4fb2a27772a05007d79b5b859ba5349b5b879ae3e69a5a3199e3ed9954aa989c3f98731b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0346
