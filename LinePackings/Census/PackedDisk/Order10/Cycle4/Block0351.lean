module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0351

private def images : List Nat := [
  0x1100a649277c193744ea2a040008c4429af8cc40328924c5ed61012538e34c002400c45c58f100c824a2f6ae4f8b4ea2a0409be2d3a8a810140208c89b5f1000823222b6bc023110a9b5f130044531e98cc460324e49570100c4521ed84cce800824cd4d7266b1c0ad301919246e2acc06008a1464f3a5c6800446cd2b8b2440290f38c4a400868cdaf008c4531f14cc0f3c5a91008b032240290f38e2f3cda91008b51012830e34b84e800c44cd4d4ac736c0c02380402a0c38d2e5100c938e34c0040314e38d3063a640291138c46021d0595b230810439a55cc0a209067b6139a62b1b8ad300c203a0c5953311810721656c8c40399048d720204a811e764a4f8246c2acc08be491b0ab30048800867cd6d019c0111b14ac0f8246c2acc00184462a297ccc2031d35953111008541e76cc80608c85cdf1000ef6a44022e327b4ea2a04000082419ab746717b4ea2a04000002321656bc48040d2595af01882521ed84c043090a6be33008866392b9c004130d25a62f0104a431e78cc041291269df163a713a8a81022c9bcea2a040008c46292f94040221503b66e0322f3a8a81024c8bcea2a04001844531e98cc041190e6ae718180e249235b404119cc5a632001840290f38c000114c38d2e01048829a77c800100867a56d50980219337c56d1cd2f200d1018825222f6cc8a031d348cf12018a988ef44004138d36ad314ac738b48033cc08090a2be6c008867412b6c88a0499148cef20182520ef9400433a0c58d33838c0111b34ae516100a43ce3010cc74d634c404509066cdd16ac734bc80346291cdeb200cd01182321737c44a400c46cdd1008c4629317c8024114c3c66e02c714b48033d8e980823c50b51012645233bc040299148cef1214021a336bc0471a025b512341c0209335366e4ac702b4c0008c4731698c8805324e38d3064dc40291138c025118e3a670038861424d5a66c8a46e2acc020142419b374480509067b613945e91b0ab300ce800446cd2b01142322336bc02311488bdb300900219f15b6324ac6e2b4c08c9e91b0ab3000a208c89b5f1701868096544a337a46c2acc0024717ac80334022198e8a573000c0111af4ac001a5eb200cd,
  0x19c0209315340e21810435630380c226271ade76ce291008b010ca149af8a54c110107cd270188814a2f6ac8c04d5143ce3010ca1324f8a5521100c7452730202429a57cc4041a0e695730088e34e295b4062205093dab230125450f38c0432852835e958da99c0c0239f269a001a48a5304403a1349c041315193ce920186741235ca13689003a88e449e2500ec24192880823bd0b14100219f262de76c6491008b78d328b0c02284e980c44c54d141c031133535235c66e3008c01daf8244022e234be6c3008a00d2f8b0c0228035a62e3008c849a670069228d07080a4cda51008854a277b410699c01a48a30090749235b44032912695f1100c8849656bcd0900446bd4900904531e78cc0a1100c745271009044de76ad8404dc982c670114613a0d9a5634b66f200d1740c40315348c8062a5148cef93da68006922806811cc58d3303086141f35a58a1100e84d2748df192c80335634ce2d200cf0094463a274cc0c2184e84d6920146139b38a4024180e645659c1a67006922800600823bd0b20146141ed9a5ed3ca2a2004810106838ab9b22f3b66a2004893220208ef42e067080a4cda56bcf28a88012004608c85ce0f019c0111b05240d3c1ea20048122040317379c02328924c5ed01146139b38a40c880823bd0b03ced8a88012002700c44c54d1214021a3373404909066add1129802193383dd33100c5452371a60209315340c1100e82d272014e640e34c8ce800446c949229820221379c007118a19e28941a2400ea23a48789403b09001146141ed9a404708c85b65140a00219f262d02500868cdcd011423223373402400867c58b341c20215269448800c45cd8f011823226b83dd23100c54523141060399359542900868a5cd0094021a29734805184c74e2971a00111b252480608c89ae0f008ca24a297b4485181074da5038c40315148c805184e8366900086141ed5a4002184e835698cd891b8ab301928900a43ce37c4f36a44022dcc9900a444e3200c25222f6cc046285193ce93008242a6d7c542400868cdaf4c64b1b8ad301f19246c2acc04080e819a55cdf28246c2acc02004663a295cd919bcea2a0401180e641255c8c20391369571,
  0xa2324e38d3050088141d369dcc980823c50b5a4738b48033d440424f48ced849a2400ea239f13b66a200487009034d0d58d424100e6ce27009040317179c48800867c98b90088141cb69c045184c74e29142403116963d424100c74e2700088141cb69cd00204d9bcab120103366b2bc043090a9b5f144046039935944043a0669573340081364f2ac04130d19ad2f74c46031514948054a0c38d2e1200a23e713b4480288f944ed740c202152694041290f9b4f1038460315149404609483be500008c538e34c040321d0595b230050439a55cd103080a649e53008e641235c80e30808541a53004e44da55c4023118a8a5f310088541e76cc081180e645659b84603151494061114c7c5337404603153496081180e64d65838c202152694061114c9bd315080c246693bc041315179d33000ed7a880120000288f48ced9bdb151c0448c001114c79d31000c20214f695ed3c66a20048848c20214f6948c500467ce09]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14040 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14041 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (20, 0x781c30781d7071166071d6f06c89506584905c13405017b04f12d01b17e04694c03c8b203c8b103545002d9430248ce01b17c01422600f0bd00309e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14042 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (71, 0x150b3519e5e31692ab192cc818a3aa1811be1692a710231b179caf179cb009cee3085312150b47150b42172a1b1692a91663e915d4a615d0c10e079a150b4d150b4b149e361423ec13d8c31348de129a38129a3c120a450d82d511a5d10d82e206584a1103a609cee10354560eb37d01b1210657c80d82dd10cb5c102b200f8c3a09cede0d82ee0f4c3f0d82ea0eb37b0d31190e07600d82f30d311b0cd2d70c5b0f0853140ba9300b6ce309cee409cee203545e089d8808532b0a5b8a0aa9ef0a5b8c09cee009cedf085313096a63089d8608532a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14043 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (1, 0xd31dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14044 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (7, 0x1c0a881aca651c02411bf0ad1b70a81ac2161a70a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14045 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (30, 0x244c41201f8c239a27201f8d179cc1235aa6220bf0201f8a22c9c9220bf521d4a813d8ba2149ca2149d2120a4f20a58f1eb36d201f8b10cb591f89c11f0bee1eb36c0cd2c80c5b3e1ce3eb1e1f730a5b881dda191d1ac61ce3ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14046 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (11, 0x781e5078a5310c2ff274b5e26b0b50781e121d0c32618de25b10e2518dd24f0aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14047 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14048 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (60, 0x38293337ecfe3752f73658b335c8dc36ea3337ecfd3752f636ea312c5e043658b435c8dd2c5aa02c5a3c3316d53552c42fcee62a43e132c11931e5cf34cbcf05c9622fcee52a484d3432a333f1a33316da2fcedd32c11732006631e5d53071423170f730c2f330711b2fc7602f49bb2800dd2789d22e9cd72e11612e1d6b2de9632d02532ac8962ac8972ccbb22b48772c5c812bd3482b48782ac8b305c9662ac8b42a484c29f2dc29719728899e2800db278a8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14049 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (75, 0x5c13805c12805c13b4696ec4696e64696e747d3164696e24696e447d3174696e34748df30d44a30d44c47d31532c9494748e04696ea30cfc530cfc730cfc3455e3630cb4b30cb4d46479a41cbf5459a76455e3944da124348984460d943e9584348994288a942487641ca732e8c423b5b9e411f7a3658513b4fcf4009b83b5b982f5a1740c27940c0dd4009bb3b5ba23b4fd43f9ac43316b51201d13f25843dcb373d313c3ec27f3dcb3b3e23c03dcb323d321b3071dc3c852c2e90de3c18e63c18e52cd02c3b98f83b4fcb3af0fc3a409d27824639c9a439409804f1873880c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14050 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14051 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14052 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14053 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14054 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14055 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x48b11d483116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14056 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14057 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (28, 0x51c22a51c2040782315151964f946a50c0bf50710a4f94684f94694f05304ec29a1023ce4e69b74dc54b4d5c5b4a63e50885cb4cf3484cf2474c00cb4bcea84b4adf4831414aaf084a63fe49f4314902bd490b06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14058 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (90, 0x60569760569c6056bd60569b6056bc6056bb4f946d6056bf6056be4bc9ac6056996056a060569860569f6056c160569e6056c05f949c5e88df53d31753d3165f56e35f56e45f56e75f56e25f56e65f56ec5d422114255a4bc9e5129dff5e88dd5e18b4129e04120a775dd6dd4f946f5d45014dc5495c7293554fe35a8e9b5d4a6b5549e80f4c325cf1bc5c72955c72940e0ee55b884d5b0bcf5a89625a31a359f2a359310158d0e2580ad057eb744f946e4f94704f054a5245c91023d55769bc4dc54a56a9bc4a63d50885c949f43056344e554fe0554fe2554eaa52518e55e4cf4f10d40a5b7d5549e7096a5f54ef144a63990885c749f42f5433270e0ee40e0ee253d32b536ce352945e525d88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14059 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x628138608fd4609ba262713c619f736130ad60830a608b6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14060 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14061 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (18, 0x6420696420676825cf652b74652b7267e930670b3766a5846623eb6582ff6487c458dd4958d13e652b766487b564293863eb70630227)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14062 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (74, 0x652b685549e44f1c8d652b667408dc7552f76e18b374ecfe67e9336ce55a6b4c466ce4027408de6e18c36ce3ec73167558d0b973c17e71606955546f4f054963050170b293554fe1554ea94f10d373168273168372c39c5549e672008d4f1cd371824971607070b28b0e0ee16e184a7043a65294566ff1216f737d6e1851528fcf529b9e6e9f7a6bcc426e18ba6d94a86d336d4a89a4698a65698bec4a89be691c7f528b6c58dd7c58d1816ce4d94f946c4f052f6305036a330f554fde554ea74ecad66c69ed6bcc066b50ed6ad0cc6a330d698beb4a89c7691c7e688af7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14063 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14064 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (70, 0x7316be7316bb7316bf7316bc7316bd55546d73169b73169c7316977152a07e16cb7316aa7316a77316ab7316a87316a9554fdf7152a50a4fb553d3127c5cb00e0ee355d1be7c5caf7de3aa4a631b7152a777ecc87152ab7d25e30a4b357c9aa67c5cc1785a276e9f8d6e9f8c7a0c4179ca8879c9ce7c9a3f7c5cc2785a284d5c437be3db4a63dc732ea676a3864f946b1023c87b19fc7b1a01791a6178dc46785a2c4a63f97aeb9b7a10dd79c9cd791a2f78dc47785a2f7316dd7316d00a42e277e5d177258f75de0176ab6b766a5675dc7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14065 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 8 62 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (3, 0x63022163021e630223)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14066 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14067 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14068 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14069 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (46, 0x6056a96056a86056a76056ab6056aa8156cb6056ad6056ac15d4a35f56ea5d421e142402808c46129a9c129aa0120a6a5dd6d05c728b6056915d4a690f8c370f4c365c728d5c728c59310058d0d0580acf0c5b2e57eb721023995245c7802f147fb42f7ef32755e4d1102b734f10d252518c0a5b800aa9ee0a5b82096a617f34817ef33053d32a525d86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14070 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (15, 0x845ac483f0b58330a807821f07118a071d855070ff10238e4ec29882aebe4cf3464cf2454b4add82730c81b0a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14071 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14072 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (33, 0x64207086c249865cd38589e687c08d64206e86c248865cd26825d586c06684aa5f8589e784aa6184aa63670b328763c0670b3b6623ea6487c558dd4458d12686c24a6487c664293a865cd46487b2858b7084aa4c8589e26487b6855a066487b784aa57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14073 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (52, 0x57eb66865c8d8589e44f1c8c8c6ef5865c8c7552f674ecfd8d2a338addff8589e58ada9c8ada3873167a58d0b173c14e71606770b29470b2958a31bc7316844f10d17316854f1cd271824871606e70b28c70b28d6ff11f8cf1196f737b899a17529b988c49b88889ca6d336c8b9c9458d16e865c8e8b29ea858b6f8adc7d8589e14cf3438873138a31bb899a164ecad489099d888a7f70b463887316)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14074 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (59, 0x93d49c7316c07316c173169e73169f7316a07316987316998e89ac71529e71529c9049401714a37316ac7316ad7152a30a4fbc0a4fc01710c11714a69423e97152a915ea1b0a4b420a4b479109c96e9f8a014bf09109d193d48791a3a7189a7491a32f732ea5935a4a58de3392da1f9208aa9109c591a3a6014a6d9109cd90c1598f8c328e89e88f8c369041130a42ea8f8c3f0a42ee8e4bee8e4bf38f0bd18e89e38e4be98e4beb8df1018df1008df102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14075 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14076 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14077 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (43, 0x5dd6759510b95dd67a9510b19b0ee69956d59812c49a92a09a09409a929c9a929e7408e099d3159a09490d944c0d944a7201599510e296cad0989b2e9510d096cacf99d314989b0f9812d79956b55a8128989b3e9812c897b18752830794f1cc5dd6699510c097420e9510e596cace5dd66b9600a89591169510c76882a494f1d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14078 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g14079 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (13, 0x9bca779bca6a9c42d59bca459bca4f9bca609bca799bca7e9bcaf79bca539bca619bca8c9bcb06)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0351
