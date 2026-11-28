module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0297

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11880 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 6, 7, 4, 2, 0, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11881 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 7, 4, 2, 0, 2, 1, 0, 0, 1] 4 11 w = true :=
  ⟨unpackHints 4 16 72 [
      (37, 0x69a1510244521e53e2aaa510104c719164bb1d52b849c601197b41020469428b2b5f2d1a02046ac24b2b5f2ac1020469428b2b5f2d1b69a1510244521e51616008a30a8883a639b969a1510244521e53de69a1510244521e520d730809d12a89c7899430804a29138bda895730048611ca8ceb372f6008a309c8942a41f4730809d12a89c78996730809d12a89c789984095430244741b807d69a1510244521e520c92a910104c719164c6730809d12a89c789880308a9c6a71a5d449f0308a9c6a71a5d44a20308a9c6a71a5d44a0819d510244521a420da99d310204521a3a02a99d310204521a3eca819d510244521a4683730809d12a89c7899930804929148bda86a230048611ca8ceb445c9091430204639744409095430104741b8752730809d12a89c7899a11804941155b5f88a6819d510244521a468201848ac1cd2ae643c31180483a554adb47ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11882 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 7, 4, 2, 0, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11883 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 4, 2, 0, 2, 1, 0, 0, 1] 5 22 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x999b510204521e492a32840acda98bca56b532840a4da98bca56c9051448cde919da30c8051448cde919da30ca051448cde919da30c9999d410204521a39ff999d410204521a3ec3140c09d1ae4acb6ad2909143020463974091140c09d1ae4acb6ad3051448cde919da3094051448cde919da309560804820d2ab9626a2a008a3098883a62b6d051448cde919da3096999d410204521a3ec231002a29927c533e6a32040951aa8bca4a8432040ac9aa8bca4b38138c09d16c8a4b1b4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11884 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 4, 2, 0, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11885 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 4, 2, 0, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (58, 0x11543098883a6399b341b510244521e53e100914610ca9ba12deb011543098883a6293aaa46b849c601197b11011543098883a623bf33db5102445222542e00954610c99ba15519011543098883a62231aa46b849c601197b5933db5102445222542d54ab10104c719164b8aa46b849c601197b6600993710cbac118e0354ab10104c719164da1225430204639723b0336b310204521e492d00954610c99ba15509011543098883a6221f12a5430104741b824a336b310204521e492c54ab10104c719164b712a5430104741b82471225430204639723a9336b310204521e492f71804ace091adb649812254302046397249a71804ace091adb6497336b310204521e492e718049c6a91adb58bb718049c6a91adb58ba00953710ccac1183f654ab10104c719164db33ab310204521a3a0333ab310204521a3ecb00914610ca9ba13355011543098883a62c0a9b0808d12a79c783f11225430204639739e333ab310204521a3ecc71804ace091adb5c6a122543020463973e8b71804ace091adb5c69408049520f3b562d2940804aca0f3b562ad1408049520f3b562d2a121f52024662a2130e12235201467326672c0119440946849f38c60119440946849f1a0d1225520146732243201221520246629e10e6122552014673226291122552014673224390122552014673221d1c71804ace091adb5be112255201467322425f40804aca0f3b562c65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11886 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 2, 0, 2, 1, 0, 0, 1] 8 62 w = true :=
  ⟨unpackHints 4 16 72 [
      (8, 0x32931188e82151b47032931188e82151b4f032931188e82151b48032931188e82151b46032931188e82151b50032931188e82151b49142b320106629e0e64142b320106629e0e65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11887 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 1, 0, 0, 1] 8 62 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x981951188e82151b77a8a130190e61141a6aa8a130190e61141a6898a1420106629e0e6278a552010662a214fd98a1420106629e0e53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11888 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11889 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11890 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 2, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11891 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11892 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11893 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11894 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11895 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11896 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11897 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 2, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11898 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 2, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11899 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11900 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11901 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11902 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11903 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11904 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11905 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11906 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11907 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11908 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11909 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x104662a48855f0b74010c242a0c7d660b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11910 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11911 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11912 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11913 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0xa4dcb644c920041fb20090f2014664a200d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11914 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11915 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11916 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11917 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11918 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g11919 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0297
