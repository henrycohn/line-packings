module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0092

private def images : List Nat := [
  0x11559204c33ad0ac980246ea79c69b89138180a2328e100d2ba08f536b004980246aa79c699d180246ea79c69100d2ba090536ae7518024eea89c69051c234eec8a4ab121f5b10103324a122179900e3328a122169900e3328a12215b100e3324a01152a204c33ad012216a100e3324a408045425479db701194988cb75a0801154888d3659c801152a984d442ce01196988cb7560801156888d3655c8122169180a2328ebd14403e42441a782040256ca93ced33a37a804d4494412216980cb751848204025aaa79db301152b88d1651c8122159180a232ce33a35b804d4494412215980cb7598492880156c8834ef01154b88d164dc8b41020564453ced0564a23eec8a4673490205e84545ed1598604684549e98808ab08d3655c8b808a91850436aea89109180a232ce04102356ce9acad05184546f279c69038c244ed0ab4ab6594404682449e7b89109180a2328e05144646ee9a4676008aa1852442ce0204674a15595b730048a308f5467640952a180c23ad0300489309453e366008aa1852442eebd24a14580239270288c75a7548cf168912a180a23ad0100ce9a889646f48b08034eceaac69a99d68880c22a48100ceaa893646c8819d69880c22a88122577809155186100cca209253ef0100ceb28946263280912a180a232ce6388034ed0aac69a3080346ce9ac69009109180a2328e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 0] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (60, 0x28405a50575048f858f205d1e2cb44e56387901b0f20342536963c57c88f35f87235a123e7042539478aff8e67430e463c1c8c7c48f86091f0a1a3a46330718660de0cc1b7198382094d941d2ab0253640e4c0c0e7fd45a40803a55404a7301c8be8522fd8a45fa0e4c080516fc0a2df0253ad028ba80e9578129d603a26f028ba41c8bfc3917e891f04109ea00e94fc129ae8726010d180c141a9c2232a8145d5074a8a094ebc0a2e980817b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 0] 6 39 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (9, 0x1b9ee2352642247c24ccb46891f443026105e74e8b4f6e151aff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 0] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (8, 0x2d3db076198500b441f158a3e25467a1844ec3319c1ef2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (76, 0x651c0ac07e258c31caf8e0a603f30ba18fd7c707a69ea05d0cc4ca381180fc5b186385f1c12c07e697431f2f8e0e4d3d42ba19817c704301f975d0c7abe38356cf4ead9e7b5d0cbecc59b194701b01f8a630c6ebe381d80fccae863c5f1c189a7a7d7432f2f8e06603f2cba18ed7c705ad9e9c5b3cf4ba197564a902d9e9b5b3cf2b25661588f92b1225521afcaa7ce53c316a785a4521afeaa7ce9142d8290d7d5023249e18c5142ed240d844b3ec29e168d206c3259f63450b5e90360d34f4f2285d8481b0a967d89142d7240d824723d08e47c1142eba11216)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 1, 1, 0, 0] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (33, 0x3807356b0ea4d61c89ac34cb807366b0ea2d61c85ac34c3707306b0e4cd61a6dc039a3587506b0e40d61a5db8397b587256b0d34dc1ac5ac3a23606c56c0e7ad81c61ac3a7b5871f6c0d1ed81c65ac3a735871e6c0d20d01c39ac39234067f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 1, 0, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 0, 0] 8 30 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x390bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (35, 0xe01ce20c37e42866b830e17027999ec566bd875f7b1572ee3079ec5663d8aca7b1596f62b25ec5643d875e7b0eb8f61d75ec3adbb8c1f77183af62ab9ec556bd8ac77b158cfc19b5ec3ad3d87597d00b2f62ae1ec55b3d8ab77b156af01631dc61c3a85ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0092
