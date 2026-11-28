module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0816

private def images : List Nat := [
  0x12d0408d463973bc804551e34c5861224a200d47323712144019959c5f612184019d55ce36a480465a234adc6bcc698d180229e71214401993b45f412184019d59ae3612144019938d9f4a4804559e34c58601208119d35d5b7011c8119978cd75011c811997a4573bb448856477a880ab44885a477a8808dc04652634adc68d00465a634adc6bc40454aa77b5027dc04552234cd866190201151b51f2646f45100e3091233a081009462a5633102011538bef46cab782044019cb3310201151a3ef2ab44885e477a8808344895e877a880ac0efbc9402312334802452ed7c5443400244aedabd44a8ace300925313195c04652234adc63310201153b45f412186011577c674121860115793e34848efbd14023123102f04115493ced1c931bd1803396581a4810094629f799a0810094629f7050698c980229e714c06652e98bd446d2ef9204401a0b01a0810092629f533102011517d2f282ccebd6634b0803400244aed7d144b02ae30912834ab33102011538d9f495004559e34c5865500465a234cdc612186011577ca349d8698d180229e795c04551e34c58604804551e34c58633802442cdac944338801220dada4a64404552e77c90213880332898de4a14406652e97c944120c022a4fade2c01186121d5b4d713310201151b51f29c575b38c40090d6194400917849f413a8c3009042a571468c3008e42a57202ce30912541b57d00455a234cd861500664ae98bd4400a4c30090429f598a8c30090429f770a8c3009242a371500664ae97c144]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 3, 0, 5, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 5, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 5, 4, 3, 1, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 0, 5, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 5, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (32, 0xc0e7c181d082c31d018c1f03183a0a2b3014565028acb0515920a2b20143af02875c050eba0a1d6c14566818c1e050ebe0a2ab814556828ac705158c1019b4143ad0287590700b20a2ae01455b028ab705156a0a2ae40c61c00058c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x1e18bc3c2d1078632)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x8872a110dfe221c0044383888754)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (54, 0x4caf51015dc202b3c4054984cb318996583a29d27081204cafe948647310caa5e389cbc712978e21202b627080ccdcab790156b343dea687bd8c8e6c90202220405426581081004948645310ca2621948bc701178dff2f1c02621968bc700178dfc2d0d5256369cac6d2958da62b1b485217889c02512921623244a40566080a9009966c1e0ea83816446c3a38c0591162c2a287dac50fb6099615)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (87, 0x40545c4cb2a331b483840ae2657c0a43241886572f1c3e5e3874c432e178e1a2b1ba8563748ac6e89485e7310c4aaa362cac709b293a6202ba240564880a88899667132cbec44f0d70f76099606613d46be7aec80ad71c203c310cac5e3860ac6e99015a85c3ddab66e4c80aa29a1ef7343df2687be1649b910153b573de8ae7bcc810108995f9203ffc521918c43299886542f1c2a62196cbc70b978e112b1bb0563758ac6eb958dd52f1b9c52178cc4311988624551b1456385148ded261f6e4c3ede26583530fb6a61f774c3eeca22f493c36a158dfd4c3ef2941a8d28352231eb5480d3c8c7acd10f4121809c400da47e6ffcfcdf81e016f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (75, 0x1201bfa40380c8066f900ce92a1ca25439648070c930bbf2616c6403a3c70659810cb318385a246e81485e68b1b1b12384a182f33b9ea2841b1afa1911ec2db4105fe810cb0fe3679f42eebd8591773cf6ee79e9dcf3cb411f2731c1ee63839cc706398e0d731c16f27a81e4f50bc9e9f773d3aee7a71dcf4dba8e05751c08ea380dcc705398e09731c0ee63821cc703381f89703f16e07e29c0fcc381f9a703f32e07e5dc0fcb0586620b0cc01619782c32f85865d6f0c72de18e1bc31b85863f0b0c7c1618f02c31e85863b6c2cd8d65481acacc341225)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0816
