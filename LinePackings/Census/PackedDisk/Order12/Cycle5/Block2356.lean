module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2356

private def images : List Nat := [
  0x9d641a046526b750069da045090d919cc100974d55104aed351e91acb102ad3232a87c4e341a0e100975d59301154309168be4d3008e942aab31234d5d01aee401a4d0091422ad26be27100d0a224cb39659d98e1a6a401a0bb4d8e1a6a401a0bacd8e1a6e401a0b04d8e1a6a401a0b122540114d3bed10091422ad06c9e7332ce200555c11212a48200d76c1d51220e200d75d593008ce51192bc2a905244618578290e5524261017820ce13ac8300956c1521224a300977d191619d6100954cd510328471857929101224a81817a308e41a540094d2bed191a140090b2b6cf01a120090b2b68f0598471854929105328271017920d0aa5d01aee401a4d1424871817a288c80af5019cd2ae69802b711a4e4ada5702d511a0c4cd659d8028d1447190d702923090a8dda5102d15118eacd278d0069d9c45090d12a330118f3a6b7019af1229759633102b35118eba62780a8a300927d9898d002bc9447190d81acc100954cd4f01ab00090b2b64f102d44114c9c5e7002923090a8bda5012f51220f3b66b00ad52220e5cda700293119cc4c5651410a300927d19613a08300976c95404c46611caa2217b8d704d5c56c8c05468261017920ce15608718179288c058d0611c244aabb029122a686bce312a50200c86ddd575606610179204a04d8471856a291058eaeba6079b08033ab30118b1a63612ad30118f3c535b01d351186855238015671182452679b14271016a20d09b806ada045090d33af00090b2b654122f5019cd2ae7113ab30198b2a636322f20094d2be91aba06610179204a122ca300947c5936594271014920d04ba121aee401a8d02ad43090c9c5e5b30029d1448190fb314271014920d000a5722a886be2733af0200555b512201d3b29868552312250200d46add7201ccb2a668552320193b2a2675523656710114919df6ab2710114919df60328471856929100398481856a2912b32710114919df463ab30114919e36702155118695d23ab1d01a6e401a4b032710114919df4001d35118685523341cc100954cd5633acc100934c55433a120090b2b69612217019cd2aeb301296119cc4c66b342f20090b2b68f322540094d2bed1142f5019cd2ae69a38069da045090d01a1523a686dd6300a1722a486d5e701154408d78b1d3bc1026d66033965b41026d66033965a28807cac2332295c2f2ab8cd408047c9026dea0341657a8808d2c233269941026dea03396501152309176c1d5928807de8233229530808d2c233a69928807d2c233229549027dea0341a580912300977a994049447dea2441a7baa9261010408ce8b2965101371848030c28d2c443a6b,
  0x1214c300948d9d340a9201a0f2b6eb40a5701a0f2b6ab50af4300927c58901a0440956ab993342ce408159b08a12a48200d77b61561af4100934c54f122ce200d55cd91012cc408d48cdcb0128c408d28d9cb1228a300977c593012d0309127d5ab64d4271016a20d020151b3268a3ce32028fb2a28934e358db24de057d0c074c06ada045090d41af20094d2be9150acc300948cdc9658029d1448190f010d063ac244aab726121aee401a8d009d641a0464eab12a92200c87b617655d01a6e401a4b10215619c895d6581af20090b2b68f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x49eff0385ce021f6b019eff0005ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x5ac8405ac8b05ac7a0dab420dab4d0dab430dab640dab7a0a889d0a88960c8be00a86de0c8bdc058e5a060a30058e69060a290a881b058e4e060a2e0b0bfd0a88070a88040a88060a88050905e2070eef0808cc070ec6070eea060a2806094a070eaf060949058e34)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 8 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0x1186b00f869608072310872d10874010873f0806c41086c608073c08074308067b08070808074d0f87200f87210f87220f871e0f871f0f86970f86980f869908069008068f0e07340e07360e0735080719080718)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 5, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 5, 6, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x37950b36458333e930350b5a350b581548d01548ce34e30533e94633e94133e93f32b3db32b0143167e42f57433072602f56342ef0c22d67e12cd25b2ba5b22ba5b12ba5b32637c22637c32a24262637c42932db2637ae2637af2637b4282c1e2637b02637b12637b52717ca2637b92637bd2235482235462235492235442536832235421f3ee72407341f3ee0230eef230ef21f3ee91f3ee6214510203f231f3edf22353d22354022353e1f3ed51f3ed21f3eeb1f3ee21f3ee51f3ede1f3ed71f3ed321450f203f101f3eda1e02f51d01dc1c1d251c1d271b159a1b15a01c1d2a1c1d2c1b15a41aafc51aafc7192056189ef017adfd15253016e82615252e14534813631f12c55f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x3e61c5396dce3e61bd396feb3853613d693e3b2440396f6e3b243e3ca6983b243f396f67396f6f3aeaca396dcf396dcc396dcd3aeac9396fec38535e396fea38535f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x49cd3249ce9149b1e346b4fe46b4e449b1e245473149ce9249b1e5488ad5488ad4488af445504447642346b62146b5ff42b4b546b4ad45472d40e4223f0e1f3f0e023f0e27448d97412b51436b5142bf3542bf34412b3942b4f7412b8540e95b3f0afa3f0b223f0796)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x5c47955c47965f532b5e652b5aa2625aa263230e88230eee5d8f295c47a25c47a15beabb5beaba5aa2645aa265230c5051e32d51e32e50282051e32b51e32c502de759e49b56459a56459950281f5645a15645a058229a58229558229251e33052a60051e331502de857458957459452a5ff56459f55c73751e2bf50283836464f51e2be54e12a534c1c52a5f751e2c1502e074f80e84e080a4d01cd4c06934b86904a8177)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x7089ed1c1d281b159b1b15a71c1d2d1aafdd67a09617ae1b15252216e8db6fcb976e929a6e929d6d45c66d45f06c0a0d6946a96946e040e3c740e3c96b515d69467c40e3cc448d926a05a16946bc6946826946f968874467c6bc40e3d0488af649cbfb40e8eb49aa70661bb8661bc062b7b7230c5464d36f65078064d3715d8f2c63efb262b9b462b9b262b9b65f54e85f54d05f54bb6182a2600771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x350b7d1548c833e94433e94a792f0d78d5c52f570477654c76d928741bed741bfa741bec741bf9741bfe741be0741beb741bf8741be3759b56741bc9731b7b731b83731b7a721de565072f721dea230ef1721de4731b89721ddd721ddc721de3710152)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x7765d03cca9b7a6d707d3806396fd77a6d577a6aa87a6a8b7ce1d03d6958396f6b3ca69f396f6c7a6bf4776597776568396fd8396fd47be0017a6e0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x5e658f741bd48e6fdd9be7b01aafdb5e65505e65525f53395e65415e654369459240e3f65e652f731ba1731ba9721df3721df8721dfc80ae1480ae1780ae195f54dc9a69ca99698f6946a840e3ca40e8e86946bb40e3d140e8ec98c7cb88d63b64d36d5e65459760de963bd095536540e3f4731b92731b91721e04721e03721e0294138880a84f7e46537e4f8d7e4f8b6e92936d45fb7e4f8a67c64a9308be9288289186af90a02937961890a2da8f1ee836207f8e6f688be0548be0438d90fe8c8cad8bdfff8a535c8099c189e2c489e2a6414c6240e95988d66487f0ca8657cf85725d84d245835c5a3167e33167dc2537bf8240dd2537bc8240e881084180a82a7e534480adfb63e7177fd1e8414c4e40e8e37e5343)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2356
