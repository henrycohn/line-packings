module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2592

private def images : List Nat := [
  0x12d0408d2a31cbbc804551e71a62c1224a200d6a39911214401997ace2f12184019d7aae71a480465a271a56ebcc698d1860114f12144019959da2f12184019d7acd7112144019959c6cfa4804559e71a62c01208119d69aead011c811994bc66b011c811992bd22bb30698d26033965a30698de60339658dc04652671a56e8d00465a671a56ebc40454aa33bda87dc04552271a66c61902011538da8f646f4510137184833a0810097a315233102011559c5f76cab78204a200ce33102011538d1f7a30698da60339658b0699daa033965ac0efbc9420118934802452e56be2a3400244ae56d5eaa8ace300909298995c04652271a56e33102011559da2f1218601155bbe331218601155bc9f1848efbd14201189102f04114ca49e71c931bd184019cb81a4810096a314f99a0810096a314f050698c9860114f14c06652e54c5ea6d2ef9204a200d001a08100949314f33102011538be978a8efb5240121a53400244ae56be8ab02ae3090a941a533102011559c6cf95004559e71a62c5500465a271a66e1218601155bbe519d8698d1860114f95c04551e71a62c04804551e71a62c33802442c56d64a338801220b6d6d264404552e33be48138803328b4c6f214406652e54be4a120c022a4d7d6f101186121d0ada6b33102011538da8f9c575b38cc200486194400915bc24f13a8c30096821521468c3009672152202ce3091492a0d7d00455a271a66c1500664ae54c5ea00a4c300948214f98a8c300968214f70a8c30096921511500664ae54be0a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 7, 7, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 0, 6, 7, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 6, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (32, 0xc0e7c181d082c31d018c1f03183a0a2b3014565028acb0515920a2b20143af02875c050eba0a1d6c14566818c1e050ebe0a2ab814556828ac705158c1019b4143ad0287590700b20a2ae01455b028ab705156a0a2ae40c61c00058c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (3, 0x1e18bc3c2d1078632)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x8872a110dfe221c0044383888754)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (54, 0x4caf51015dc202b3c4054984cb318996583a29d27281204cafe948647310caa5e389cbc712978e21202b627280ccdcab790156b343dea687bd8c8e6c90202220405426581081004948645310ca2621948bc701178dff2f1c02621968bc700178dfc2d0d5256369cac6d2958da62b1b485217889c02512921623244a40566080a9009966c1e0ea83816446c3a38c0591162c2a287dac50fb6099615)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (87, 0x40545c4cb2a331b483940ae2657c0a43241886572f1c3e5e3874c432e178e1a2b1ba8563748ac6e89485e7310c4aaa362cac709b293a6202ba240564880a88899667132cbec44f0d70f76099606603d46bc7aec80ad71ca03c310cac5e3860ac6e99015a85c3ddab66e4c80aa29a1ef7343df2687be1649b910153b573de8ae7bcc810108995f9203ffc521918c43299886542f1c2a62196cbc70b978e112b1bb0563758ac6eb958dd52f1b9c52178cc4311988624551b1456385148ded261f6e4c3ede26583530fb6a61f774c3eeca22f493c36a158dfd4c3ef2941a8d28352231eb5480d3c8c7acd10f4121809c400da47e6ffcfcdf81e016f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (75, 0x1201bfa40380c8066f900ce92a1ca25439648070c930bbf2616c6403a3c70659810cb318385a246e81485e68b1b1b12384a182f33b1ea2841b1afa1911ec2db4105fe810cb0fe3679f42eebd8591763cf6ec79e9d8f3cb411f2731c1ee63839cc706398e0d731c16f07a81e0f50bc1e9f763d3aec7a71d8f4dba8e05751c08ea380dcc705398e09731c0ee63821cc703381f89703f16e07e29c0fcc381f9a703f32e07e5dc0fcb0586620b0cc01619782c32f85865d6f0c72de18e1bc31b85863f0b0c7c1618f02c31e85863b6c2cd8d65481acacc341225)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2592
