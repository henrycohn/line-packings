module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0031

private def images : List Nat := [
  0x855237de4a200ccbc880542af48ced121d4200cc95a0a9288085aaf48ced01152408cc8de8ea3d239c6ca200cc93d238de8a200cc83d23a5e4a200cca288084aef48ced122165100664aaf011528204675aad011548204674eed3d5ed8de481008a8008a408cca5e6e1d5e985a4c3008a3204084a967b4ab90910200ce5d6cc9008a408cc8deae130c075a928a4ab130c08da927a4ab31002a3152bbd31a3d2395e0a200cc8bd23a5e4a200ccabd2395a0a200cc82880ada4f48ced5c523acecc200ce82880bca8f48ced5c5239de8c200ce03d238d64a200cc100cc8208a7deb353080952d148cef9c5235d6cc200ce9288085a8f48ced0288084a8f48ced0308054a9148cef300487308ab4675adde76ce0a200480008a408cc8ceae1100682152bbdb5100cc7208a85eb311804b39948a57330804b3910ab573100cc8208a93ef5a890e200cc95e0a5008c408ce9d6f0331d41008a8de486dde78564a20048619d42004885a4a6d5e785a4a2004850910200ce9de8c30048b308a7c675300487308a8ceb7619d6200488564a8008a408ccb4eae50910200ceacecc8090e200cca5e4a6008a7184885eb3a19d6200486ce0a819d64080454aad1d1e985e4c3008a32040bc2547b4ab1d2297de4c3008a3204074254bb4ab320409d9d0ab4ab130c09bad48a4aba808a8204675a6d9008a8204675aad1ba69bd186011516d1e785e4a200487891251006652f15091261006752f195de7542ad408049091051006652ef0115261848752f18dde754aad408040308a408ce9d6f0bd5e75426d40804018485118eace36628808da9279c699008a82046756ed5091261006756f1bd5e75466d40804009105100664aaf30804bd1c88357311006b494c8a5f511006b410a93db530804b3a08935759d523646eb7180411804b41cc9a575118049220eaadb75008c92046856ef110069214ca45f7628809bad489c6931002b398aa453332040aba12bb4ab7808a92046856edb808a8204674ead008cc92888856ef30804b31c8855730008a8204674ead11006b390a855b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x3ca430620910b1ab616356824585048b08070c360849a00c0480005a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0x688420ac4a09e0f1c3810ba7479a0e8f33969495285ad85a50ecac4a1140f5a2b14462a3d00e042e1c085b380d90607998d82e5120059344204688404c0f32199613303cca5c5858b4a080accbe2d28645a5248b4a4c142d432d2884562500a0790940f63070ba04c83f80c02f92004c2224aa4117ac44e42889ca81e0f040e17d41c30d0e3c111c340038a41856749894aa911391222beb044e558dafad19161e2272845d3fa0ab1e6124e0c2271f00c04781807a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (89, 0x58c373e17a27c307d0c61c2091c42b15f6562510f077a9587983810e2701b3ce03ae1c0aca38156c689164ac49e0a8eb03448c25624f8f077a1c079f3810c4701b2ce043a9c0acd381572827a90f07341c086f381590687e30f07171a1f9b3c1cce702180ac593158a252b171a7c3078f860e9c075f0b18ae163158243c09f0bd03e179e701b4c2c6ab058cf60b1aaa1633d0245748488d22d2880562c9cac57e1589452b171c56289854788048ae80911a0561e64243bf9c08723810e0701b40e03671c075d381596701d6ce05649c0ab738156a2ab464b4a2995893d151dd656287c5476416943f2b127e562880547891c07a0380f3c70218ce04309c06cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (53, 0x228ae54511968a1de8e04399c06d1380ebc702b30e055c29858c5038f08a2b81144630a8ef04515c28a231d143bba28778380f427021913c3361c06cd380eb49e19b4e05571c0ac74c380e8a2b9114465140f59450ef2702178e03649c075938158c702ab430c8786144b4515c48a2320a07902486ed4a2412186449242fa86145845160c8a2c0914581a28b05470e948a2c1114571a288c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (63, 0xd246bd7c2dfb88d895a0b56e41631b48d2b491a15f0b80cc363d682d3ac1655582cbaae799150fca349e72711b1cb416cdacf35388d875a0b54d646bda4f35388d915a0b64dc60e560b01369e8d6b2342d27a0d986ccb294ea582bf6687e218ce6d2c1601343f2a687e1cd0fca1a1f935f0ba8be174d7c2eb16962261234ac27a34b4b012f85c15c1b2cbe1755706d02d05a85a0b4c5a57b560b30ac16192d2cdc5a5878b4b3016965d573cca5a584d50fca969601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x4e05b39c0b6518363a502ea460d91940bad3816ae702d54f058c8c1b132816fe306c3ca05d39c0b4b38169a702d44e05a79a0b132c3656602dacb0da0961b2d281756502e0c90d8f940b8124366640023460e26880c831c1aae3070f450dea880c851017461802442009d582cc0a87e1e0cb0b2c1613813ccb027990b4af42c166e2d2c325a5984b4b2aaa1f882d2bf6fe0121f03aabd059776244cb059a0b4b17169668790eaaf218cdd8913ba0619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x581839af0b6ab83655682d2d68589582bd0a0585aa8e6d538642a70ba35037a9c470f2c15ed4c29d54e1905c47135286aba1244d46165e84913a48619)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x3e0633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (28, 0x9a0b3982167b102c5cd058bc20b3d82167e682c561059fc20c618218bb082da61062ec10c617c18eaf02d65e05adba0b1d6a1c9ed439f5c05d2b60d856c1ceae02df5a8742b60d836c1ce6d43a6598b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x1901677202c6e3059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0031
