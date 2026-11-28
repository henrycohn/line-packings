module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0891

private def images : List Nat := [
  0x33102011517d24ca204022a277ca1220048a34ef50954718048a59333208100947aa424308033a0bacc4e928803452ca0a8a200cc8a5f2a1a4a2004e821a2451860124f5444a9b8c02522c4c2a4019d358d2c854801224d3bd42430c022a4fa4448a30c02424a7999240804a454f12a2e30092a31228308033a4baa62901193a8d6e330d4510028490f01a4a2004e821a2580ceacd31610d11008aa3db24096033a934c584832481008f3aa86a2040229ed940526180453d31a0aa6011527a62c348801228d7c540940c24368f2ac13511948a46779a82011528bda8981b581844521e272880332a99c4116115499c6974c51a38c04288c148c02328f4c560588ce9d4ad820d41008a93db0402040091269dea129c6011948cd201466e3010a2305061006755699d45251006439911228c300907aa5035248101cc22a8692880131c8854d2510026391069a924081071151351440098e44aa69410203984500d2820407308a054c24426d2adc0349440098e4404861804549f1a51e022a503b50213944019934c69078912a28ec201429b0803220eac4545100643993a0a2a200c873272151440190e644d020048935f45094e3008c8a6740126e3090a6c2a203eb2410cc5445101994925ea21aa0122126bd4403c0454a076a04291804551e98b04861804541f2a09146180474152332481008e8aa917808aa48ed40986a288013a089009372046a458babc04542434b0c244a0a202ae3324c1a5f48008a38091ab902930cba3c04542434b0c244986012af54448930c02520a7880f9c1046514791a0a20054721a079150acc676a1a694102055c4544d251002a390da9a0e408136114060d2f9400451d829b880342ab4d0516100674d6971a50408156114b70d31a480461d429b080342ae4c851510067518914480332897c940938c2441a55d60f01152a0d2c33e2022a541a586101f58208c928e0888cc950ab722627d186041444c5834be9201147930697d600228ee60d31a480451c0f0115090d2c342434b28e01147]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (2, 0x108ba0108b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (44, 0x1e25811e2580130cd4130cd3130cd2130cc9130cc8130cc7130c8d130c8c130c8b1d1984130c8e0b1f450b1f441a1aa51a1aa7180a92180a93180a94180a95160a860d0ac50b1f290b1f27141b2f130c7f1112b31112b11112b21112b40e0c0f0d0ab80b1f47030058090904050bfd050bfa0708c8050c10050c11050c13050c12030017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (62, 0x130cd5130cca130c90130c800908e00908f11d37d7130c8f1d198b09091e1a1aa3180a91180a901112b61112b51112b8050c03050c1d050c1a050c30050c2d350c170708d73308e41112ad050c1f050c310e0c0b0e0c0c300c0e1e21361e21352f1f5c2f1f592f1f5b2f1f5a2f1f822c0a1e291f8f2a2500291f8e0d0ab726212d03005725000625000a221ef8221ef92016af2016b02016b12016b22016b4221efa2016b30300180909330708e6050c25050c26050c28050c27)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (28, 0x3f0c743f0c793f0c733f0c710708c20708d30708da0708db0708ef410a8d0708d80708f03f09510708e7410ab30708bd0708c93f094d3c094e3b08d93c09523b08ed3c0c753908cf3908ed3b08cf3908d937094e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 5, 5, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 3, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 3, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 0, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 4, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 4, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 0, 5, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 4, 0, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 0, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 0, 5, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (41, 0x432c3668278c68278b68278a682796682795682794682792682791682790432c1e6610fd5b2c3b653832621b7f600bae5e0bd75c0b475c0b98160b8b520ac45128215b2900591ac84d0b98560eb1442e1b442e18442e1a442e1954153d520ac15128204e02804d0b474b0f82490a68462c10442e11442e12432c14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (75, 0x4329dd4429dd4429d94329cd4329d94429d64429224329d64329c643220c44220c4329224429dc4429d84429cc4429d54429c5821c7e4339fc4429cb4339f84339f3621b7d5e0bd45e0bd35c0b465c0b97800b877f0c1e4908e24908e5442da6442da4442da57c2498442d9f442d9d442d9e43222344226f44226d44226e43223354153754153a54153c7c23747c23757b1f797b1f767b1f777b1f787b1f7a7b1f8c7b1f8d791f84751f92762539751f91751f93520aa77223597002066e1a686d018e6d018f6b1581490a59442249442246442248442247600ba45c0ab6600ba7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (26, 0x9f3c41964add964ade9c4a6e964ad1964ace9a421a9820c4964aec964aeb9416495b27559137959137cd9137998a20559331239137cc8f254a8a1f8d8d1b0a8a27f48902734d0ab6871ca1850384)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x160b7fac1a9eaa28fd5b28fa141b274d0b97160b81a81a89a626bba42835a30b2da10b87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 4, 0, 0, 5, 5, 5, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (44, 0xd62c33d42f18d42f17d3300fd15932b35b117c3603ce2818cc5968b13183b1318eca0cd46610ffc80ad45b2c227c357a7c349c7c349daa2062c7295ac7295b8f254baa1f93c51045c05c8bc33d75c05c89c05c8a7c3604bf2adcac1a9caa28f48902c14d0b46bd1246b131967c357bbb0b0ab82acdb73979b43f1bb36598b13189af0297)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0891
