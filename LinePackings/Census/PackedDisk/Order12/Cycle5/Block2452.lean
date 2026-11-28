module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2452

private def images : List Nat := [
  0x30057a30888494f11815821c465a6b11813ab98455a290184baba0895da511813b3984552299090c200d0aadd6028979522c48cef69a1240815b388a1da934c58a200ce1da8b4cdcc200d0052ca2323348cef880977184aa490d700979184a8d10d999ca200576c1146891681812a288e7da933c5481008c100d64288eacd919d9c35c686011891224c300977c5541220c30095bbd521220c30096abd52100d78208ca494fbd2513bd481008cbd2493c58a1008e0094f9190ca5e25859c35ce8601189100d19288eb5189b0914718109288c0526233acb2b608919ca20056ab510055e454ae71a62c055e244acd2ae0605e2464aa919dea00914718109288c019d040813a308a0204dac240229e7b42a40090d3be4ab3262011513be889d52023ac35b606300558388ab4d89955a0342cb1a5c4940cb6dea023923331c8100959c556331c8100969c554100d7a288e9a591838cbada60231233bed59c5481008c84ae40090d3be8a1a6b68cd8e3008a75a62011893c68a33aca100934c594951a0122cf3c54471013ab14245a2733288100978bd526a04fbca8022a2764d2023ac35d606a4520232c35cdc6a4d2023ac35b60675520242c35b646610099d9c68556341a14508179b88c332c8100938bd5401a1250915695f712a4e300978a594aa04dbc240229e7a8916718109288c052ec22a2f38d33b00957184a9410d052e61224f6957004ae6122156956e85aa4019cb1a66c942e4019cb1a6ac90916718148a88cac2e40090d3be4a8cd20232c35d5c665a62011513be88732a2011533c6c871a0a200576c914ab262011513bec89d9cb1a6a401a0d9d5cb1a6e401a0d710099d98255227610119d942451e77d5a034acb1a6049204f6d2c022a27b99d2408158b08aa99d040813b308a30053b388aa45898204dada40229e74284fbca802322771a0a20056ab5128204dbca80229e7a19ca200569b5108d9e022a876c902ac2e01224d3bd445090c200d0acdd69008e408cab4595899ca20055bb512899ca20056ab512bd5e022a476c1028091671812a288ca5de022a476c102b51e022a476c10284ae01228d3bd44bd1e022a476c10201853b3a0869575b42a01224d3bd44bd1e2449478b080959e2451478b08095a22551874b88085a6033a8b1a584819d4408179b08a8090a200ce9d9947c9478de8201189619ca20055bc112619ca20056ac11250090408ccb4dd530053b3088a3d513005573088b4553600977184aa49106d6035cec6011c930057a308893d513005673088a4553600967184aa49104095681812a308e819d240815b308a8008e408caa59938090a200ceb5192,
  0xb891251015838cc12214510179b8cc1221251015b38cc0115682052a30ce85aa01224d3bd4401190408d49add60114e408d48cd960114e408d2bc59465aa8100913bd5233a6a200576c11401156818547b5120115671852ab51033a2a20055bb51233a2a20057ab512652e8100913bd5233aca200556c11212256718158a88c01190408d69add5121ca200d59c596121ca200d69c59412216718159288c1220c200d59add68204d9daa0229e71220c200d69add40114e408d68cd950114e408d4bc593600978184a7d1126cae01228f3c5449b2c2011513be88b19ca200556c1126d660342cb1a5c430817921446468f1180d9220475aab30051b30889514f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1914bf1914c017147e1c1409099e0008164913a92113a9201ba0a9099e0108164a12e7521029271ba0aa059b9004154711485a1029260420a31a14171914a21914a30a972208164403e6dd06936f04153d18975017141516232e1593db0a972308164114a4e6099e0208164613a6231023a713a6221020640a972508164203e6e2099e0308164712e73f1023a910262610206606937104153a114654059b91041544114f8c1023a81026251020650c94840ba06b0b8d920f05c2099dff08164b0e66910d94a60ba072059b8f04154903e7ef0c94190ba0740b8d9d0a972408164307d290099e0408164807d29502223d0224e4021fcc06937004153c03e6e1059b9204154603e7f002223c0224e3021fcb01860b01860701860901860a00058f),
      (1, 0x1a1483)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0x2217a208204c08204d04200022177e08204721940208204508204908204608204a041ff9041ffd0d9fe40c9fca200d880f05ef1e9f5b08204b1d9f34041fff0b8e100b8dcd08204e08204f04200808205004200a0b8dfb0185ff0420231f86500b8dfe0b8da808205808205904201c1e9f511d9f2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1ba2891ba28a1ba28e3f13be3e9ef93e9ef83d95453e9ef73c1ef33d953b3c1ef43b1b933a1372394a06394a0537b55535d00537b47a35d082384e2e384e2d37ab223694c53694c435cfde35d0691ba58735cfd81ba2b835d06428e2df2ee4b61ba58803e6b21ba2b903e6a43426a52d99de1ba58933438d1ba2ba2b405332afa132afa0102fb2102fb1312ac5312ac41ba0151ba0161ba0173059973059981ba5592f5b561ba26b2f5b571023c41023c12a1f4728e2e02ee4b71ba55a03e6b51ba26c03e6a71023c61023c32a1f492c60bb2d99df1ba55b2c60bc1ba26d2b40621023c51023c22a1f4807d35307d3511ba55707d3541ba26a07d35202226002225f291ed628e2ea2718ed1ba5582662e6241b642419c725a2442419c6239ecc),
      (96, 0x21fdc0d9497421c055138ed0d943d509ca747c64e47c64b4fb58c47c63c47c63748d42a48d4294fab491029644e64be43677b4d640a4367cd102faf1029664219ef4367dd0d94b10d94c20c940d341a1a4cc0722da6914bc38832af8b1029654a1900493adf0c94250c948a47c62447c62340c85948d40d10296140c85b4367541029632da84e2b3e2c10296247c61b47c61944686403e6902da8502b3e3146d3f041d29640cf8b45e12310263244686341d29440cf8d4367401026342da8512b3e3b2da84f2b3e381026330d94be0c947b4217510e66de0d94a127136e2417210c941307d36a41d28f40c65307d36c0225102713892417352713882417342417331ba28f1ba2851ba28b1ba2861ba28c1ba2901ba2871ba28d1ba2911ba288),
      (86, 0x35c6f337b55035c6eb35c6f75b948e48d26f1ba57548d26e1029671ba00358e5441ba57603e7ea1029691ba00456d6381ba57756d6371029681ba00535c6d01ba57235c6c75347bf1ba57303e6d534295b1ba5744cbe4e32afa3102fb05a29075348141ba54b59d4b645e0de1ba54e45e0dd1023be1026351b9ff15348131ba54c03e6d958e5451ba54f03e7ed1023c01026371b9ff253480f1ba54d57546f56d63b1ba55056d63a1023bf1026361b9ff3551e501ba5780e66d60d94a51ba006541c371ba57952c7c00c94181ba0075348121ba54707d36b07d36d1ba54907d36e02225e022512021fdd52c7ca1ba54852c7cc52c7cb1ba54a52c7cd25a247022511)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x7035ee1ba53c7035f010262f6f4f511ba53d03e8481026316f4f521ba53e56d6391026306ec5981ba53a6ec59702250e52c7c41ba53b52c7c502250d6d8c056d8c076d8c026c86936b86886a06ad6a06ae6a06a16a06af6a06a26925406925416925426925436925446545ea2ee4b81ba54368673a6760ee6545e82d99e01ba5442c60ee2b406566c5e966c5e71ba54066c5ea66c5e86545e72718f91ba5412664b82419e0649ed8639688629ed161930d601ac93c1ef25f13035e81785e81795e817a5d01775c00eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0x793b1971c1c871c1c971c1ca72a0f472a0f972a0ef71c1b871c1c271c1b971c1c371c1ba71c1c40d9fe30c9fc91e9f587841b41d9f3225c1b1703fc271c1b571c1b67841b325c1ae770890760e8d750e39741f813f13c273422372a0f672a0fb72a0f071c1bd71c1be71c1bf1e9f5a1d9f33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x872b1808205508205604201008205308205404200f0f05f01e9f5d1d9f350b8dde0b8dae08205108205204200e1e9f501d9f2f0a99a0871b7635c9f735ca03872e233694990a99a108163b35c99e0a99a208163c03e6b80698e204151386bb2632afa2102fb985290a84a08b84a09684a0880a99a308163859d9961023f52a1f5e0a99a508163903e6be1023f72a1f600698e40415108351f91023f62a1f5f0f05f40a99a408163a07d1f8022266291ed70698e30415128264cb25a245239ecd7a0ddf80928108163e69254580928208163f81d3af7f921704151f7ec5d380928308164066c6557f92180415217ec5d57c0f6d7c0f2a7d893a7c0f297b88c27a0db108205a08205b0420251e9f531d9f2d081651081652041597081653041599)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 2, 0, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x99191547c5e39897899897a5989773972ada908dbd908dbf908dc0961f91961f92961f90961f99908e07961f9a908e09961f98908e0a8f06288e05ed959f638c0d86949f3a8a0d7f89863c89863e89863f8885af8885b093190647c64d92942292948992940c91a168908dc4908dc6908dc78d9e8a8d9e8c8d9e8b8d9e9f908e0c8d9ea1908e0e8d9ea0908e0f8f062a8e05ee8d9e9e8c0d838b11928a0d7d89865e8986608986628885d88885da)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x1a12561a12751a12659897a39897721a12749c8db89c8db99c8dba1a125a961f859d93f0961f8a9c8e03961f8b9c8e04961f899c8e058e06368f06268e05ec959f618c0d84949f398a0d7e9a862d9b86379b86389b86399a85a39a85a49a8631)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 2, 0, 0, 0, 7, 6, 4, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0xa00734a00736a007359f07199f07189e87209e87219e87229e871e9e871f9e86979e86989e86999f06909f068f9e87449f06c59f073d9e87509e87519e87529e874e9e874f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 7, 6, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 1, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 6, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xa10667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2452
