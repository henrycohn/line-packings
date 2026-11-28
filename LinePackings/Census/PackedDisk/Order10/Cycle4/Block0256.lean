module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0256

private def images : List Nat := [
  0x718022322a4cc48010ce8b1733300413a4a4404a010c89b9b0138062224c54008835c22acc00448a031023380c010468290e018405222f2b4060088c7a93110104940ed5b80d43c50200cb000c2838ab4b0041190a7ca2c8c88a03102339d0010466a9128490d1388032e1353c48200cd700c283173492134344e200cb008ce612325224f54448200cd2018e928f14080e340449214c0088c71973820d00088e4b1721200622a2e648022398a3c6489350f1408032c0430a0e5cd2c5224c808af301cc008933a9309b08a039023414464dc04c0c26c90f1408032c0450a6c3c52e300485123263840341c44cd8a50804321b07c806129102b64e1280623130748041214c3c66e0104832a2e64802221468c98e00806221ec5400a120c49c1cc33804141aa4498e008933a93064c8a0390234004545804b8c20088a61933740041190a6c1f20088c520ef9404a010c86c1f201048331707480a831022bcc00010a708ad30000010466a90e53c0414986440cd009d151133010c2839ab4cd2374e0b019a51ae137240461d5283d022b4c058e0993406794049ba065b502501848c8677a24c0104a7191001942612334b890929804b8c298dc982c066940e1188c8215202a0f408ad30223649c90196590d9072406594808aa6c1a5c633802645444cc40922062adcc92a0f408ad3024c010ce50910011cc8197240a6c010ce509109184043e2a2b663725910114742a6f808ad301c6009915113310206920ad7a88a945804b8c210144920ef6c14c945022bcc08224d708ab302089b5c22acc003046249c8541c6009905113382a6f408ad30040440c49b98a008ce2224c54080639428c906648043394244080732065c90220193719704098474cc05c102010c2839724b0022418a3ba4801046531e88c88064c467a91063804341424488074cc26c10a0094821a6c74008829c22b4c012006541c464802440869298e8224a708ad30144945804b8c29120a6012e309c60099049172019d320a2c521cc010d0509121024a418ad838ce0099349170138064418454a0a931022bcc064c04339424418a939022c4c0010c2731704cc0c010ce509100088e520ec9424a831022bcc0,
  0x1ae337240461c698cd8f011470124a8b069719d3835062a840408c06be6b2c55243e022b4c064951408af300023220e2ae6c44a0d708ab301c03097069533700c25cda54c5109b5c22acc01be3262406594699c5cb019a5718022324a4c46f94189019659a48c03942341e78cd4d00905901447c0676a20e935062a840701844cce35c1e79454d0090501e0f5340241552231c04c0c20088a638e99c0077c54d009050408a6012e30800511f019da88cc890314233840822662adcc10112818ab731922013158cef58e6d8240471c8054a2c1a5c62024a8b06971a4a43e022b4c06380411a4a4426e835062a84074c804ae271b40464dc65c102930804c5633be634add101187100ce820ad92a6c2013158cef1008c520ef94000129062b60e944890314233a712240c508ce48e6b7440461e239a58f01147102069a0ad7a84041a4a2be2c04489031423380c2240e508d058d33834067966b2240e608d09b8804ae271b4809322a19de858e698340679404129067b65001848512336394c446422bcc071802232295cc4a010c89b5f000e2972c06694ce0088c8a57388e4f62406595239c5cb019a51200433a2b6cc0e835062a84000e2f62406594060088c7a5712014c8c8677a00a43e022b4c003151408af300034c5cb019a59b0890394234080129066ca0e011c69b0698a8c0121448cd8e50804321af8c802221468cd8e01046429af8c84a010c86be3264889039423422f99d4d0090501046429f19b2322240c508ce9be27534024164f89d4d009057308904142349932240e508d02018a9b86981802548864b1d048e5163c0451d238cd8f0114700984999315b804309cc5cd31338022324a4c44071a702ada87300411a4a4422793d890116390e2963c0451c038a58f0114761802245ea4ce512280c408ce0104a419b283806121448c98e249516012e3090a93e022b4c09c48a03102339c030a132ad2c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10240 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10241 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (73, 0x787bb0f0f781e1ef83c3de8787bf179f662f6df03c3e1874b310e96801d2ce83a5a2874b300e965c1d2ce03a59f074b3f0e96881d2d2422b4e8b2baf152d9208b31c5350e8787cc0f0fa21e1f5c3c3e68787ce0f0fa4195ae84ea6b89317a1140da0ca4dc0994c8787d51095161d0b903a16b8783a10f074e1e0eb83a1760742db0f07581d0b843a16a0783a20e85ce1d0b683c1d18783a80e85d21d0bc03a16f86c0eb0cad941671a828b5304949608acec0e0e84190328320660640c80a5a38112e900206c033a1a04ca68049ba00206b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10242 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10243 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x3cadd474b4b0e63ee1bb4760e0e940994f0383a31ae0803291d80994e0c2d0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10244 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x40273c7c5fb0849d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10245 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10246 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x518a9302f005f8fa0b8bc116ac780a3154594a3cb29470518ac2ca52e14606c1c1ec8132c62a8e46551a14ac72b144b572896aa512d6ca25af9547220a310e5344b028bfb932b1f2885fa510be8a21801390472646344800e49001b12806524006e4800e09001a91c00d228ea414606828c0c8517972133680e0f5c84cd98132c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10247 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10248 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x29783192c14692bb49002792004d24009c0a5bd8ce34a829747052e906432140c8879899bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10249 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10250 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x420ac24801749002d92005c45b1f68948f0c4cdea11aea4235d8865564c4cdf158e5a421e46843c99072e72019ba3f48b07d8eacf49e11e66732b1cb0512d409958e9de8a626563c7523a4e478893231924008a48010890021920044240082470010accea9599d12b33ba4266d8e220f1099b53766066c0404d807d9a80ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10251 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10252 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10253 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10254 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10255 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10256 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10257 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10258 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10259 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10260 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10261 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x1320e1a641d761254ec24aad84954874b350e96841d2d2c3a5a3874b4d608f34be3b8d7a8df2d10c15da624b972c172e57ade3aa5a294cb38c6c116642c23e9574bc629a86d5af1b2a8134513092a905ec498bf29b12d1262f89dc7703c1d30742ee0e85ba1d0bcd44c25291456512f90a11d803a1710742d50e85d49e3b853c76f0931214ee2329dc46d3661d0225d14c948a9630fd2b590248b5c4866fa90cded1d84f2330bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10262 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x1b244ab95d6f72a2cce22379c0c618e63ec1bb4703768f1b245937c8ce6ed298da650d48a283648b16b044c9e3b918e995a78ee063a654c74c4da4dc6356ce3693714d17621a2ec329145e4f1dc49e3b7d9f4f7b369306525aec8a98d8e98a311b0f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10263 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10264 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10265 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (74, 0x218478c308ed8b310b165fc1fe3b6c6417c8c82fb0224722cbf7bfc76e639ba2c737418e6e1b2a0968a51fef62085ec1eab45d87899032f938658e6e7bd8800639b9cf2c6a5e195c44718f88e31d0439760873243c6aa639b9ac737318e6e14308f0639b18c7362ca6855356ad4853c0eca823dab565c263317cb3724cac8dfe3cec1cb668209cd070c12082741442fb8112369e4e249c838139c3727385b00509c9918fbfc76f7e8034fa5c45f270eb1cdcb7b0ffec73729e98723cb1a874e40cf0cadddd9ebbb71667504ceea09a1d3902b9b22a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10266 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10267 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x11b185a1847931cd8d639b1cc44fda3634ec6c7388d8c2b231f8a4240648c7e19090171b1a724241b4848352400991b185e3e449470a0b639b151c28323634f46c739)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10268 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10269 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x3768fc3a5b6074b6e0e96d6ad71fd3b8ef87430a0e860e1d0c224aa4127711d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10270 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10271 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x26cc2e4d58bd99a37f305ce5c0b768e63f11bb4723768f650beb4bd85c97b0b52d617948a24ca17d56b044b285f6654c5eca17d195317d28618da4dc6b2af5e693716d175c9a2eb829144d942fb1285f419f4f8abacc9652558c8a99250c2f49dd72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10272 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (58, 0x27616b4ec2e3612550c24ab184955074b360e96861d2d303a5a4074b4e0e9694bd46f57a8dfad10c2a330cb447816855015063f15a294f3f974011664ac23f0574ba629a8715af012a811a512db13d0950498bfa9b1221262fa9dc7743c1d50742ef0e85bc1d0bd144b6ca9144b512d7325526c3a1718742d60e85d7285f5d368708931224ee2349dc471366228225d39d966c96311273663248b394866fc90cdf11d84fa330b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10273 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10274 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (91, 0x16a8c72d817c4596c4b605ef635b0ae5192dc2e208b2d87635b0edf710410e60821ccf04398608734944b522896a758398608736410e6f821ceb0439c20873b5b0b53b556435839a6d55935a24daac1ced6c2d4a2cb70d60e67b5564b68956eb073ad60e606540d44cac72cf2add60e6fb3c9b56181a899592d60e6c26564d635b8499590c1cb698396d0510bdca217c5923258b2d85635b109918e12004a2400c0fa5a02c2950be966dad00c2480186bab36d680607b0f8f04679208cf2c119e67a61cef4c3a6bd982d33307a961d34ccc22bab4056804aac33caca4a86b0cf255c7c778652d55d182a5873d23307a8e52c6ecc169c5b4538b69a6643d4cc87e95a2152321e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10275 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (60, 0xc12e67165b22c6b576017358b2d8f635abe50be7ca17d4953178ca81d6ff0615f43f17b0740d175c6261e6d8529d942f9cf61f2650be9ddb2b578653111c4a623894410e5e821cca512d6a08735410e6d821ce77b2f4a50c2fca186429986779a98214f0032a071265637679012c3034132b24b1ada9072da8a217e13948927293d635ac09001f3e9681b0a53f285f35ec3e44a17d27a61cb76cad2e9971bc3297aae8c351ca3a9990e39b329)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10276 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (77, 0x575671d32e6d28615e50c2ccce4d0aead10ca4a9afe967e6ca48bfa5a19b291afe9675fd2cd93a2d72745a890029d75672d217ab28615a50c2c4edb7eaead133b3eda50be66826d0ce94b19d29773a52e674a572400a4fa59bb4456526cc08ab8f71a09b633f2efe7e5e1cfcbc1965b1b3f2ef67e5dcaead439f976a4e2d0e741eb938b419d07ab360ed66c1d92400b048015f30ce9e619dacc33b3965b172b71764ee18aead446266ef22d1f63a6d19531778d4b6208731944b602896c30439c716865932b22c44db2510c08a2180e190e07a61d174cb8b09a199bb304)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10277 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10278 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10279 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xea33afd4676fa8cec4597edecdc5bd7972faf2dd2019b7403371c31ca3a872df50e5ce95633d079179c02cf30558e60ab5ca117b90031f00033e2338bc6018b88ce74597e9e30097c4672786394f00032dab079b560ef6ac1cc597ec7f8eb7b560eb6ac1c1e94523d28a7bea5f62cbf5bfc75c821cbf04399a1e347410e6b821cdd0439d36abd7ed57addaaf59b55ea76abd46d57a7daaf57b55eab7abfeed57a6deaff8ff1e65ec4103d83d48396cfba256e08273c1c30383860b0413a8a217b592324b2464db76d0a2cbf56e6e2fdbb6de4c8c7b6edb813231d264642ff1d75fa0093e97107c9c45b55d59ec3ff6d57557a61cdb3caa35b95fecf2a7d6e57cedc57b629e36be372a6643badcb47578d2ea31b6),
      (13, 0x77e083efc0ff165fbbbf03e70c727ee87dddd0fb7b60e376c1c5e700d1ce01a79002af519d2)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0256
