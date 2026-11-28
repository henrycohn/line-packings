module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0892

private def images : List Nat := [
  0x12af5205261a08149860128e540489d184041c658093abd02530d01228f510128198024eb04094c33848a4944041c6600958204664dcb1228c200ce9ae266494400a8e440ce92880155a8809146100682dd31228a200ce9b22674a08102ac228049c1023328e580937204655191012ae408ca8b26244944019d16522f01133a1daa1080fac90433151354024424d7a886a080454a2f6a053200cea2d316022c22a9338d2e148c02328f4c566a0804549ed82262ab0803220e5d41382046231cbac0801224d3bd4e3514400a0d44a29011d498d6d33453ac0c04288e801b591844521e083502349d5596a28cdc602144619945080474d3180a7569808511c83524a1020e23242ab5e602144819d3608048556990aad81808511ce82c69ac880334cca204023a6a8a620232743bd4261a8a2004e8225014eae3010a230408d64a219cc499d35080485589a2404646635b8c28308033aab4cd9440804544ef94920232911adc633208100947aa42551860124f4c4546100674d698894e3008ca453334c4022a917b510a900674d634b21520048934ef542440091469dea8a40464ea35b8c2451860124f5444a9b8c02522c4999250804a452f12a2e30092a313599006745634b2290119498d6e30051a308a449e7a9a4a2004e821a2580ceacd31612a69410203984500d2820407308a054c24426d2add035248101cc22a869288013a086b4d4920408388a99a8a2004e821a034944009d04344861804551f198914618048494f33248100948a9e2938803428d5a629011d3a8d6d330d4510028490f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (83, 0x313010475a3b475a35475a2e444295441c80422f1541598e3e25783d20213d1f693a1a4101417401416601416d393e7b014c190f2c510f2c503620d0345e0d345e0c105039332add312d2801416a06351c2f66700141630634940369f501411d2d0c5409092c0909312b5b562b3b4728544d2737ce28545c2737cf2458ae2364ee2164f314232314232413207c13207913207a13207b13207d1320c31320c41f20b20f20cf10252e0f20ce0f20d01c1a981a23041801fa161a6a0d01b60d01b814233e14233f1321f81321f51321f61321f71321f90f22371025340f22360f22380d01e30b166e090af406274806392f0453fa0369de013086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x14249928544a2f602c4f221c28545a03695a4f222f2458b12458b02458af235e3f235e3e2f602d6b69046b690303695b2358222358212757e70627460369584f2938345c84345c83143e8a332ad3332ad2312d2b4f2c26062ac62f602e4f2c0323582023581f23581d695118312d2c6951076653925f49245f492366539865537c4d3d314d3d2e1052934f39f44f39e74f398c6339583464985f492f34649714249a1423a96055095f492d5c824a4f221f1423b06055195b542e547b594f22314f23bf2458bb5f492e2458ba4a64b75f492c5c82474a64b85b542d547b664a64da588e03522deb5753e1547b114f293a4f399b345c6a4d3ecc345c69143e8b1439e3332ad1312d29312d2a5233554d3ecb5083f14f2c0a4d3a034a64db4883f6),
      (11, 0x6d4a1f6f2aee6d487d6d48974f29d24f29bd4f208f4f22064f291f2b5b522f6034)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (33, 0x9099e090ef882553482552780153b8015401052850f3a1e0f3a1d7c207d1423a61423a77f21ad1a239d1a239e1a239c1a239b0f23c410253d0f23c37c21f918020f1439377a37f37420377931221a3922772549741f7a1803ae711a6a721b77711a68)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 6, 4, 0, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (24, 0x991aa49616919616948c235c951f6f951f878c23a28b1a3e8e0ab593278c901ab6332aef33274a8e0b428c39258b1a6d890a3c890aed870a9f890a29890a2a840a4f870b64840a65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 4, 0, 0, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 0, 5, 5, 5, 2, 1] 8 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (32, 0x9a09619a096b9a09799e13a49a0d969a0d1aa225e0a216e09a0dac9a0d069a0d889d0e229d0e219d0e659d0e649a09b59a0f2d9a09919a0eb0a112ef9d0f509a09a89a09ac9a09809a0984a112f0a112ee9e155e9a0f469a0ec79d0f519a0f86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 5, 5, 2, 1] 7 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 5, 5, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 5, 5, 2, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 5, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 5, 5, 2, 1] 4 8 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0xa71348a50ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 5, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 3, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 3, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 3, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 5, 5, 5, 2, 1] 5 27 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 3, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 3, 0, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 3, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 0, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0892
