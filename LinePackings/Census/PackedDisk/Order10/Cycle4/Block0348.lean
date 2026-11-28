module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0348

private def images : List Nat := [
  0x104a622277cc04131468a5d301150121d369cc81024d8bcab31002545af4cc403388a4c64d30048231f19adc664c024c54530804441ed5cc44019488bdb3100cc221f382cc20110e9b571709100199359446011c88adb31180463a295cc46011917a5733100264df14acc40098e9452b8008a121d369c0e30a4c59531030c2945654bcc40099193d2b138c082e692b4c2012137b5698090e0117361c0f48e2b200cd008ce229b38a60a2024f48ced0288083d233b5b179e6a200488bd239ac80334c20120e93569619d00115348d402304884de70008a121d169c440191093dab008cc22a137a444019528a5ed53080945233bc46011109adaf1180474e295b4c2011d383569100ce4495169502010ce9456d74c4801991594ce0088c9452b010464426b6bc8082a4c38d2e2018a938e34c0ce010488cdab4404a019d3695d2330024c545648ce0115148d80309d35953113806222336ad239ae2e3008c48e2b9b8c0230077b6291008b038cc00931514005120c38d2e1200433a335b5805124e38d300088a638e99c0060088c7c52b79e6d8a44022d023020d9acaf30102839a55cc04129067b613808c072e692b4060088c83d2b038480199159402301c88acad000c2731654c5c60088c9452b000c2645654bdd3330024c54512804341336bc0430a0e6ad33010c274dab4c44a010c88cdaf50880646693bd238be6b200cd58e299b48033d42201cc9a4f1740480199359404309cc9ad311200433a515b404309919ad2f0008053d233b542010c89b5f1935f12a06b3000612910795b330048511f164c0233a08595b201142931e74c402018888bdab010483326b8bc02010c88adaf0104642a6d7c4022314889df30088a61a2974c020188a8a5ed001237ac8033480120cc9ae2f0080433a295b4041190a6be337b6279a88012080732061ae4883848019935944a0188c9a62f54880645233be4d79e2a20048035e78a88012004120cc5ce2f00806229317b4807418a19e6864cce0115148c8063a6a19e28128043226d7c4d00088e9a56d1200622a717b4022398a49e320088c7192b849d0330024cd45120043426b6bc04119125b5f10180223a295b40a2019148cef,
  0x6008e34d634c408119c45c5929c58b1b8a83000c219c25c112740cc9006922944042423b50e00904641e75484e800c89b08a038c4609315480812a003b08e0100a808ed4398403a661ae08031c021a2a120402220a69df20184472931648c0139904957212010328af930062094e6c9100104c3293193c041290c3c64e3008e60970448c0139045cd91008c4621f254000209466c10e01844539336400e61a002a04a509802226f3448e0315038d3250988900af34006209507b51200886829af44902542402b4ce2014c9092e34004138cc5a671301c2411b154c40419c45c592008903216d93c8c04d4e38d3020182519f2440041314e3a6702018670970448045090c9c0ce1220023a6b334c0241c25b5123008e9096d44040322046bd5200904519f164c40222066add2000c2411af54404031ca19e2810090419ab74c40329047c59361012728678a000219c25b510008c47293164806111904add22018a908ef44006711824c552201423426d43c02400ca8b88c038cc8006922840411467c593000c46092f540806184e92e09000002092b33404129067c593000023116d43c803094e9b510200466222b74cc2039045cd91008c44326f5440a2090c9c0ce310107096d448d07004c9a48b8204e900ab3300a100888b4cf02848800ad338003094e695100204e800ab33004032024acce3080e811696480c208ca9bd1130810411ab74c06111888bd52008c453a2964c44021467b61302044519f164c002284c79e2901802411af54402019c45a590100d0439a55ccc0141c8595b201002519ed44046022046bd522014243270339028008e9accd33a001326922c04508d09b50f6c5f351c0448c024008e8accd0118232a6f44542900888b4cf0180e6096544048041c469d522018232a6f444067004c8a48b0008232a2d43c02021c469d5093db151c0448c00111467a591000c0131e922c006bd4701123]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13920 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13921 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13922 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0xb45ca16a31e2b5ae80a14e870acd1247cc226e1c5329a089b85138fae248f8444dc308568710ad0c1fca483814906b24200646c00c8d40191c04e39b0c491c17ba8828eb2051d6703a1d213add40199a846bae0721be0ca9541752580f4340066680859cc0e2e981d19900666e052b8807a28803336)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13923 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (25, 0xcb0952761283b08889b1c292aec12447ba248f7444dbc90d9fb23c74845520c86d001031091f14f413ada87b987046bad1d94de382f706e5e80d331400666632c2746011a0bf115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13924 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13925 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (24, 0x2f3c8e5e7910ae3e616a06d342cd4677178bcf2415c7ce3206f2620ab4c2d001707cb0734445e78e8b83da15c7ca2e0f945aa4e4b114f15c7d02a03325308b4a00691400d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13926 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0x2729c23ec7846d52012f7501f637536a054571f453749ba6166833b8ba7d8f7cdaa3e25ee9f3ec7f89409e12813ba5027b36a90277148cda81595c7d236a8fa771498fcb3c1f96793f2cee92059923035a142df47c0c8850b6d038f21cf17a4665328aca291387a21c29233b8c0850b7106f2420724230b3f67d8e90daa41839a543f5d427d8cb4ae3e59e9a223c3c746d5210ee2911b502d2b8fa675c6f8e78bd9c72fc37621253081cdaa3f9ab0ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13927 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13928 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0xe153d4a75ba94a133229aea528494e3d9a3d29b4f9f769f2cfc1c29ba94eb63115e63b14094a75c294a142a1432a303194606a09c7cd5082229f0ba53e17409c7cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13929 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x2a430e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13930 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13931 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x31568c5e9f68c55a359c3d82c8fb8591f6eb23ee5647da2c8fb2591f7eb23ef9647e12c8fbb5936febf5a317a7dcaf4fb76817c2bd6de17adbbac9b845face6ce1ec59c3d7b0839e64021ab215919008ab3311e6582ccb215959008b31b0f462ace6bd3eed843d73087af610f62c21ec18061eaf5b845936eeb26de17eb46af4fc25e9f7cbbc3d1701222dc095561398b468b964dbdac5a2e578488af0355584e7aa852a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13932 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13933 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x2f4fb86d822abd15919c1cf36c10d6f987ace1eb9ba5f0af4fbf6d822cbd1595b00b33549cc6b012ad5273da62952e00d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13934 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x1ce3df39c7b07c292cf7277dac04b358097738f82d60251ce3de39c7ae79957ae71eed647d9ac8fba7a1d6cf3301dce3dfb9c7bd5936f8f059b1ce3d8b9c7af7715c4c6c3cd8d87ab1b0f6760332ea0251d04d039c7c2738f80e56821c611138408b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13935 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13936 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x1900893ec110640218c8044190088bec111)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13937 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 0, 0, 0, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13938 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13939 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13940 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13941 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13942 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13943 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13944 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13945 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 3, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13946 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13947 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13948 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13949 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x2421d24882d39105c1211f3e44597c847c18fad9d1d045a35753c6717b8b8acb170bb22b039c4f2fc88911d0f3efe1e5a2c3729d85e36909c66a0d7524171be81e16900c351fc5ea3f4be1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13950 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (36, 0xac34634a223e94448d28890ab933f54277e1787b54c09792b8cd502cb67c50cd3eb88a6adaf372852944635288c7a5118b49cdfe8da125132fda1633b41c66a7c819cf4b409d575f382a1a6e75c4d1c6a9994f131cd165f9894b31bf950a792952224d98dc94502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13951 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x9105d15d2bceba156d6f094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13952 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x57f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13953 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x2421d2c882d89105cb211f424459e4847c28b85e11581d2d64a3c3cfc28796930dca7ad192859b2fdb2de0962cc52c0eb343db84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13954 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13955 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0xcaba19ab975f5323ae9ad0ed247dba3adab409b6681374cf97af9f2f6b3e5e867cbd3caba6b9574cb3952866da9ecdb4779827033053d65cc3ccaba6f926a6f24d4fe46a51c7b5758c2ccf163e06263c4c3b4111f5ae22e7df45cb44bcd43b852fcb0a537c7d68dc19375802682ffa395f3333bd187b795296ecdbc5d9b77bae61d6e2f82e550fdb8be6b717b971aeb6dc5f15b1a48)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13956 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x6b72ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13957 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x1bf4dbf4d686ef1a3ad026df9f2f773e5f1ee8bddcdb475982657745f1ee4bdedc97c98c2d076ed22ed1a458b9683b22653064ca6c3470b717bdaf691edc5f25b1a479105db222d1a2e176c3cb46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13958 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13959 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x3bce5e772f06eddd6bd96adb161d4e2c7d3eb32e93740b7a84c6c74944e91121d00eb39cd5cf37264e5637fc9720392e3e71b2a1e297a737521384a55704522)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0348
