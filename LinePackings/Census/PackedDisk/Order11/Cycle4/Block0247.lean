module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0247

private def images : List Nat := [
  0x12af9204c3416024eb04098672e2f0115498d2c309157a88081993122b25100e332357808c944695984893080351cb8809372046a322b1224a200d4645e2451860120a93d429b080341d54d051510067326961a8a20050449e681002449b57a84e5100664d31a0a8a200cc8a5f2340801224d7d142538c0232299d586a28801490f8d5e022a511a58612186011557c67370d31a300451cce20048836b25090c3008aac9f13310201151a3e50356481018453e4f0119488d2b309ca200ccacd3134c4022a917b502a180464e295ba606d6061290f29a44009146be2a14480332897c942538c0232b14ce4f0115488d2c3091461804929f17c404652634accf8808aa4c69618407d648231513b4d592040711511548033a6b4c58089152abc676a1510119498d2e34cd451002821af04446752655b50291804551f14b00f0119288d2b330557100694169a0a6c200d072d207808a9446961853200cca262f50222332932adc8148c02328f8a5758008a93c6961804a39023498b8891051006931f57d40454a234b0cf9008aa446961804abe08130cb989157a88081992012b07204c32e624560a201c664a00ab90234d6568e497c28c019656c0efac9402246a1498401a8e4c5550119288d2e308158b904928ed7827461850415721518401a2b4bc130115078d2c3090c3008aabe328cc697d180228f0a808a93c6961a500119478d2b339a2442b23a88015080332497c142a1006649317a85101992aa5ea2405251006a312f121860115583e4e81db59280448c48930c02414fa8050510069312f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x11256c0e0a780c0f30080a240a08e3080a36070a78041f42041f41041f3b030a5a000031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (39, 0x150a361e1f421e1f412b169a2b1699080a21080a20080a22080a23080a312808c7080a35262348241a34080a34150a35150a34231a340308e3150a312008c70a0a5a1e1f3b1b00310a0a541c168b1b002f190f3017169a171699150a24150a21150a23150a22150a2000002b13168b030a5400002f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (25, 0x380a2e380a16380a2b3b0a183b0a2d380a6b3d0a1f3d0a193b0a71380a50380a6e380a763b0a6f3b0a51380a72350a9a370a88370a89350a8c330c203012ac3012ae2f08dc2c0c722c0c78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 3, 3, 3, 1, 1, 0] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 3, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 3, 1, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (1, 0x3508f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 3, 3, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 3, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (46, 0x6109a1630d07610eec610efc5d139e5d13505f17765f26dd5d13a05d13535a15415a153f58527f563f67513a22513a20513a21513a1f513a25540d46513a24534229513a23410b0f5123c545007d4500664b0102420f91410af94f0ca24d0d554b0247481f1a481f1b461b38461b39461b3a461b3b461b44481f1d461b4345001d4209be410a413f16c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (18, 0x692d3b563a296a4ad9563f6a6e3f036a4ada6a4ad76d3f4b6a4ac669406d53422a534211450067660a85420f93410afa4d0db2651b04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (13, 0x7b2828660a84420f92410afb4f0ca04d0dd2790b85762c3e74351b7325c5700bd8610b0e4b0245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (44, 0x8a0dd3880a36872c2e8539dd834c1b563f69512c55512c53512c54512c52512c59540d4a512c5883417253422b512c57630dd2630dd1630dd0531c4461092f630db1630db2810d9c410b135120d1450081410b1051223945007e7f11e77d18337d1832610af1630d53630d55630d54630d52630d514500687316c27316c3610af24b0101)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (84, 0x8f29da630dcd531c37630daf630dae630dad810d9b810d9a810d99810d80810d7f630d897d1809630d4f630d4e630d4d810cfd810cfc630d087316d47316d57316d37316c97316c87316c77d186a762c3c7325d67325d77325d57325cb7325ca7325c98f2c2f630dcf630db0630d507316ca70117a8f39fa630dce531c437d18087d3532921b89921b8f900bd6900bd5900bd85d13a85d13a65d13a75d13a95d13a55d13b65d13b45d13b55d13a15d139f5318ca5318d55d13655d13635d13645d13665d13625d13545d13515f17745f17735f176a5f17685f17695f176b5f17678f2c3f8d35225f26db5f26da5f26d15f26cf5f26d05f26d25f26ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x7f155d790f7b950a58950a695f17655f17635f17645f17665f26cc5f26ca5f26cb5f26cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 0, 3, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (23, 0x810d8b810d98810d7e810d7b960b6f960aac810cfa810cfb810cf39d16be9d16bd960aca960b869d25c19a1a71960ad5990a3d990ae9990aea990aee810970960a57960a61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 0, 3, 3, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 3, 3, 3, 1, 1, 0] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (26, 0xa30fdfa30fd4a30fd3a30fd5a30fcaa0134ea0139ca013a29e0d009e0d839e0d9fa30fd2a71505a30fc9a015599e0f26a30fd1a0150e9e0ea8a71593a71595a50f4ea309d5a309cfa0155c9e0f78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 3, 3, 1, 1, 0] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0247
