module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0031

private def images : List Nat := [
  0x1225051006651f26008fa41471a586a4440229f2445277b274508049a46b746ad30082921503008eab60e20135919ab1b1c02469251c6971a8c1008a8c91003aa2349656a22f1a5949acc024854680d05a5c44c46b74ead3008078d2c945660100074c4682cad4024a1308033a291d12e8cd86011530308e30910aadc061206122555d00c238c24426b001847184884d6403146121f59c102740c022a546100c518488566ea446c4cdc40196fa1daa94102011c2820c022a5460e897464c3008a1301233a914957591daa839020100482902332547004e418045424c882846184874d6290206651e92ac0091186121d15d46b8266e3008ca024f22a271a5809b08e30910aad235c275718046080aa1912795b071ab0200486c950349040094fa308a03232a39233ada34c2b37100658db24d606011ce34d8201131a2804342ac749634808674d9482c691011271a0d2aeae34d8201151a22ab1a5d38b08030912518046468e756065900264d2c33a6201131a29c68304022674500ce608044c64a1220e200cb9d18aa484c200ce8a4403228a934af8880685112595af009146114f3c67033a440090da2a291bd959a880301634ba71610065100c8ca8e48ced58d30acdc4018024488aa3cf161995710024424a1220e200cc9d140119ca232a99c5d581984009534d5237b250510068a46f6524a200d448dec9414401a6b1a5d48b080309d04180454a8c619d31008a8d11548dec8c94401a2b1a5d3a3080338d06080454e884ac7174e8c200d148dec9d144018067304022a32412406455472467a09ed01a4b4c08e04ea2341656a0487b40692eb020215588cd2be48151ed01a4b4c0936284e200d0aa40aa448c99c697100eaa99348cf1341cc100899d14245146011919b8ce9b040226345247372eb0200cd98e2c4d5c401962441c4019759b08064e8a8a46779a124100253e8c702155118919e60111d2342a95b40c509c401a1349a0e608045524833a2c1008aa490674d8201151a200e9d44682cad4398a1408034aa901a1523a6b1a58e042a464d233aa8074c8c8a4675328a13880342691410a3008ca4dc07309030912aad4ca09c401a134b1ca1408034aa9a8e6e5a604019b53a5d19b08012814611c6122135baa0240c2449abacc04718488356070090309126ac13011c61220d590149a99148cefab8048184893573a008e309106add4012061224d5d660240c243dab,
  0x8b0ef552481009361dea8d102012333b54fa204020092620465c68e01193119cbac100256223317372004a4c4672db0428548808c4cdc674c048d18a38d31a0d6e4cda6011f21a5948acc024055580ce4cd8400a0b019c99b0931556033931612829ac067262c202034b24f59804ac0049b98a38d20251e2449ab81a4f1a5948acc0251e34b23359804011d511a0b6c90c9a84e200d0aa69150984019d34c8d5680487c5440446b7266d300808a84c200ce9a480540c2436b371010518486ce8e40a903008a7c98404a06121abab880548c243db58008aa20466466e0114c408ce9d6001198822a717d04874c8032e3460950410066ce8e0128c408ce5ce0252204019b59ba003488eaac69630d4888044be4a50a8c3008e4ce0a14a86011898b81022a46121edab8d4608044c64a7d4ed54a081008c351c400910929028388032e74600825519279d31008cc9208a8bea0331c4009109280233a4a23131a804ca410451df3101126114f3c6820424a221a77d00e30aac22a3348a4853cc0242ad71a90200486c94e142a4019699b1311add49b4c0200ce810024364a030047ca0a38d20208d463a0b4cc091add19b4c023ea76aa3240804000ed53e0810088149e022a346188053c48936b0320557808a8c9862024a1220dab8cc8808fa49471a502a3c045466c320557808a8cd862028f1224d5c0c402a22451ed91880540c243ab3620505180464a8e40a8e3008a8498404146121d493102848c0229f46324023eb051c6940a4a3008c8d1c404a06121cbab1c6a304022a504100c988ceaae08121d1200cca4942441c4019949284034088955af50a12438c0232aba3ced54a081009079daaa4902012af3b5528204023e276aa924080403ced54a0810082451c401992828cca388012212519909100243e8a121d3200cc8d1526008fac1471a44a8208033a7460914710066464a8a46b7526d3008202244551e78b0023394464d31a0810a911269dea331d0200489514252204019d59b050428c023275745277b29250804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1240 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1241 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1242 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x10167007092f01859fc0c2cde0c00e9030ae403003dc14018406168002090a01859c41020180214fc030ae48103e50042b0400133f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1243 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1244 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x303bbd181ddf0b8e4205877e22b4ac21446c609a0d68410e4e20872a121d8d088d6bc446b6020872c0fa116070565034e16e158b120c46c805a2cb42b1640120f4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1245 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1246 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x484d14232b01914e1a084aade407a9a203d468906f704430da22186e203d488f87c00382a0c1a6f820b3d4b06235202cf53a158b260907318f09a1474590020866e1cc0cb88219b4382a081c15080e0e5c8d94d6c34df0636535a0c46a38d939206af17a320836)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1247 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x2e347a293e4f132260ca23e262c3a5d273eaa0a234f09913084b84fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1248 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x2c1732959f4e8b05ccc555cd52c1732154f5e8acfa78555cd62a9ebd87052a0382a061c1591)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1249 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3704ba1e48780dc12e46a57e4470b8b2315fa4dc12e66a57e34bc7011d19f6918afce978e03090d1f1c02544b813a69455102e04e81702750c812e26257bf0e0e5c170274524ac385e58462f2c151702749200a6c6e098b3c902b1b82624d4afcc8e2615462bf41b82628d4afca8b837b4499bf9f1bd60fc26068740882e04f41895f08b813ca1c15072e04f49902620c4af861c1cb72e04f3214848d04141e5e581b2f2c2497960b4b813ce8005683704c00b89c3060777e2e39093f09780b0efc85695827c6f7d3daef99b82580f24fea6e095e352bf01d84080bcb06a6e095f352bef9ce0fd0e8cf8a5e581d39c1fb04869b4e0129a6e09613604a71a95f84d21b105c09c43316ed9702704b8138a640957312bde8707528b813846045842f2c209796094b813865a03d8),
      (13, 0x2e347b4d2bef2695f74a23e282c3a5e3e37bc9f1be04f8def67c6f733704d41195811327028425570)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1250 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1251 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x2a8b8e13874be5e389654433a2a21998bc70f6a88670544331aa2198166774eaa2e4a522ab8978e245510ce6a886652f1c3c2a219bd510cc4b0844c579062abc8319545cb2ad818855172a2a8b945510cd25e3884544338a791451385b54aa2e494e1df9978e21d510ce4a886642f1c381ce0fd5510cc2a8865f4e1d2d86234f54ee794a4556d0c46a308219b144e36ea0594a4f320e270efbc311b1a208726)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1252 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 8 54 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xb93b445b97082dcb83d6e5c52b41201)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1253 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1254 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xbe0b725f05b82f42319740060ba0036)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1255 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x6984cc3504b7da61db6d00f5c670f7d330940196255ac90c17638605b1084b586156ec10057)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1256 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1257 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1258 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1259 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1260 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1261 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1262 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1263 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1264 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x6d0a5337047e9b823f8df0c506d0a80b603969b429feda158e6c079f3603d11b823fcd80e5b6c079fb704869b42942dc11f46d0a4d368528db4293adc11f56e08f8b58024dac0124dc0f9a6d0ac5b685621b01e70d600a3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1265 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1266 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1267 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1268 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1269 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1270 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1271 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1272 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1273 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1274 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1275 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x83949c41ca4ea2c156af10c278a8473b9da79a08c0bf04608e73b4c2c020774ec20531258d5758bbdc403a7dd62e9ae769518040ef43da2a1d62e990d656373b491c2995c2122a6d073df9839ccdc1103820103a50081d3090d2eb9da3f206c0f90081e04cad2e1a43619d62e90e768f581a06cc02077ccc5bdaeb16e07f09d23f423b5f44e84662de63316f1bac5bb5f44e90fa27463316f5bc43095dc93c0ee49de7724f13ac5de9d62e96fa392f772941998f0e1f47258e7697676a9bd3d5dc41f10420f768b90e0e9cbac5bb1d62dd6e769de7429fd39da561daa6f8f553e1793d88bc430a1e2184ce769e77429fcb9da5b9daa6fae7698676a9bdbac5de5d62ef0eb174a771de739da549daa6f2eb174973b4ed3a14fe1ced2485a03e0728082b8c1300640e72e0057a),
      (52, 0x698567b4c29668415cb411a706610a5cfc29c67814a13c0a6e9d857a4e4239a6e35e1340b5c991382cc8e3f6625aef20224c9110a3c88852a581551202247970527c80890e4044892c0ea49110a2c80891644428d2b1520948dbbc9885324842c4fe155e901127488852240449320224a901126c80892e4442921c1d3b901124480891a3c038d1e01c5758b5c4702931820061072eb783975dc6c9fa1d62ddd193086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1276 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1277 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x2aa291d551581aa8ab1d5451aeaa279f551514a90ab6d444b9aa225bf4e09988e067352c59ba9a12674b1668a48ab0d2c57ee922a254615c9a30b405185946883dc94447f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1278 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xc42a2e621516928aa32f10c31c02b30e01597f00acc6eb1781758baa614df3f0ea4c69455adc29bdc39da5e1ced36d697ab97c410b3dda2ec38395eeb1700758b7fb9da56b04a73169542e793dacb9da5bdced358e7698873b4e1bac5d4f00aad6e7695673b4cfbac5d49ced250900538728083df47e2efc431d7d204cbe8fc3de89862c6d17b795991901134c888642ec2a79222191ba80d7dd4063e3c039d1e01cf8f00e857c03f2c6d268f882077bb46abac5c12dec9e7636903b9325c5c0303adeca23636912b1b49fdb44e6dd62eb36b682673b4bcda5eae1f10410f768d60e0e573ac5c0dced2b769542d793db339da5c1ced312eb1758b3905ed8da4d6c84cb0eb1705b1b48258406e2be00155b06847280845719e81ced2aeeb17574f0ec456c1a02b044d1569132),
      (67, 0x34c2495a611cba20c97a08cc5330865e7e11b7a00c719d8498e7c23926e33999c0cba9b9c09e69742a4044e5222194839119e6428aa4044d520226bcb8725c88864a4044d9222193ca0b1a48089d244432b20226f90113848089ce4044e32221960e0e5848089ba4044db1e01d183915841c8ad23643b4eb1702839117c1c88c7242d291508f0c634aee31a5f5ced30f0081f0470b8ce41a26f1e1c50eb175673b4aac0207c61ed152eb175573b493c2994ae0e497d0723bfc624c8629e34b14f1a6121a38c42a2aa51545128aa24eb1701)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1279 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xe18b5ac7031c7a211b7cf121ae685baf2c48535e2d01c964e4e38c35eb1e67b58f345aa64d8991a3839da37f862db4e768dee18b6cf15a3ab58f261aa6464e00e3770071fb8038a1c01c3ce00e1df0c5a338039014d08f1e00e2970c5b6f80389fbe016fde0d256e8690774346fb900fcdb8deced0d17768675c302da8758ba88c0efa3662dafb11780d79a2eebd158358f267aa646683948fc5423be08c085100cf573b4a9bac5d41ced3b6e76925758bbfc650475e2185ae769fc758bbe39da7c20e7bb307398c82203939da701ced338eb16f773b47ec0d8f19d62e9c690d7c73b47b40d1371f46929a94c137d1a48b9da6cdd62df0e769f5c129c93c430c1ced3fae769ab73b4e0bac5df5dc74a6e7695473b4cebac5d3dced3b8e769f173b493394041b4e0d13a40653),
      (24, 0x839491759225fac9131d448a0eb244b751227fa8913c303ddeea244ef51227240441720220a901104480883240440d202209901103f488b3e40440b202204e911677488b37862d6fc316b6)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0031
