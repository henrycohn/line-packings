module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2138

private def images : List Nat := [
  0x12215b100b9b8cc12257a900d5c0ce01157a20519b0ce0115792051a30ce999d5b08098b08a355a205e5071149b89159180f8a88cb80909984fab50b14d6605e904118f1556604ed04118f05e2614e8a221cd030968cd3479c6b8be8405e4c3090ba9a0db80457c90a85dc0226a25326760092b184fac10b30054bb0927c549018526da1479569018546c256795698cec4026aa119cd1180ebca0caa56530052bb090abd49a99d3b08098b08a1100ead9905a667020526da90595e760094b98517c90b7de44046881198b100d69a8954c58f4ce24056ca119cd10096ac0d34adcd809179180fa288c70092a9851bb50bbd5c02266253227819d5b08099b08a019d3a08098b08a055c02266253227100d4ba0938bd4d100d68a8959a58fad9c02266253227009159180f8a88c100d2aa091bbd4d8dde404e881198b055e4046481198b7da440560c3090b7de440560c3090b30052bb0907d1498de8403e4c3090b100d4ba0917c94d100d2b208fac14d1598034ea88396512206055d25119661014b262233a6b5101493ee61220d53ee022053ab0d053ee022053a30d040812a36ee22a27552e0220519b0ce332c204dd4511100114615196821d333282059d25111012246041d45119633ac2041146115240812a42ec229e712204049567199454ae022051a30ce7090605a925119180906059d45119315da8900c55d60e74d34b80833c58a05de69284d2c51415e6aa18114b08eb00cc24ea883963419c20425661154a4ceeb29834c0804094604a16611d51228ab18119b08e732a0240d3b284871a4405d9440951552e24100f6c8d070906056d251191419c20561661152719820561651112100ca25110732d38090605dd451193819c204916611544094605e14611d364d36a80871add0342aeb08099b08a01190708c9ada4b92854646c6011c93566eb08098b08a732c0240d3a2848532c022053ab8d0890166266233aab6101672662342ab01182540d6a490f8901453ee61224d9205453ec60119154ae24100dac0ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (81, 0x209d88432d2c82763104ec39396c71f3b424e5b207ced10f9da000942220efc8fa9e28049d23cc9627783c8e69ea1b68b128b3445f74bcd2352110aa32c9bd267cdb8c71f50e4ae928b5ce516704c723686bd332faefe5938f0afb9c145ae828b3841af444a2d579051d827255c4916cc88555103a8320a3ca3e69ec725750de37319d1640d4acc02555002707167b022b08444b3a5004ab20092aa009c5002508083bfd0a93da0127442a83f85507e0aa0021540002a7ff0452520e986c1149442293104525e0d7a28151b44229fe8352b205362e0a6c54093d80127af024f62049d6c093d7002713)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 5, 2, 0, 5, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (40, 0x5b3a94b26a9d6cea7ac9aaa4a9286aa5b654831630920c4a928e8a4c816cea62c9aa85e8ac4aa5b5574a31a2931a5b3a90b26bb964d532d9d4d593552acec5954b6ba9062b50240c9c17f1349392694594a92908a5a3920ba322931f46267a8a4cf51499ba3133c462d528c503d14b54a2933c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 5, 2, 0, 5, 4, 1] 10 222 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 5, 4, 1] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x900e0ede47cab4c5a3498b3ab7b1b534732a68f3492152900e014a61de988dec647308262914c7a6e61394413727a543854a61ee48c364921ab859e5b0b3dc209b93513ce3a0828336471648c334f4bcf9d8853367a9640382c80703900e0d201c126139f4b37549582e32486f24037fc74b1f8948d1192d060989f472a2d8e97a9193a1a32743c12a5b799a4719348a32691c5aa5b799d0ef33a19e6698bccd308948d50b3d3a19084c2cf4d82626504c4c5e665d3cccb9799d20f33a3e0011c3f83c37f07a6f81e8dea2c73cce4a77033ce42ab5d0335b90c1872182ae4305dc860cb90c167000b2da46cdbc8d93691b46d236ad26185ac8eeb498636930c4d26191982d5b2058b621bd6c437b5886f6310dee),
      (22, 0x31048be12d1dc21de7821e8efc336de27ceba774574ee8ee5083db1e66b51b6f6638aacc715d98deeb00b954c79e6ade8049214bab7a035f1f72be3edc92149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 5, 2, 0, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 5, 5, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 5, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 5, 2, 0, 5, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 5, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 5, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 5, 2, 0, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 5, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 5, 2, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 5, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2138
