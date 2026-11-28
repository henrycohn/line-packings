module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram91_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_14_gram113_run0 : Option (Grid 12) := box27689_14_gram113_run0Rows.map Grid.ofRows
private theorem box27689_14_gram113_run0_eq : (box27689_14_gram91_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_14_gram113_run0 := by decide +kernel

private theorem box27689_14_gram113_run : box27689_14_gram91_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_14_gram113_run0 :=
  box27689_14_gram113_run0_eq

private def box27689_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram113_run0 0 0 1 7 (-50403822783732) false).map Grid.toRows)
private def box27689_14_gram113_left : Option (Grid 12) := box27689_14_gram113_leftRows.map Grid.ofRows
private theorem box27689_14_gram113_left_eq : splitChild? row27689Orientation.signs box27689_14_gram113_run0 0 0 1 7 (-50403822783732) false = box27689_14_gram113_left := by decide +kernel

private def box27689_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram113_run0 0 0 1 7 (-50403822783732) true).map Grid.toRows)
private def box27689_14_gram113_right : Option (Grid 12) := box27689_14_gram113_rightRows.map Grid.ofRows
private theorem box27689_14_gram113_right_eq : splitChild? row27689Orientation.signs box27689_14_gram113_run0 0 0 1 7 (-50403822783732) true = box27689_14_gram113_right := by decide +kernel

private def box27689_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram113_left.bind (run row27689Orientation.signs 10 0x75a375a1a187a087807350434371827132717031))).map Grid.toRows)
private def box27689_14_gram114_run0 : Option (Grid 12) := box27689_14_gram114_run0Rows.map Grid.ofRows
private theorem box27689_14_gram114_run0_eq : (box27689_14_gram113_left.bind (run row27689Orientation.signs 10 0x75a375a1a187a087807350434371827132717031)) = box27689_14_gram114_run0 := by decide +kernel

private theorem box27689_14_gram114_run : box27689_14_gram113_left.bind (run row27689Orientation.signs 10 0x75a375a1a187a087807350434371827132717031) = box27689_14_gram114_run0 :=
  box27689_14_gram114_run0_eq

private def box27689_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram114_run0 0 0 3 7 (109985226354600) false).map Grid.toRows)
private def box27689_14_gram114_left : Option (Grid 12) := box27689_14_gram114_leftRows.map Grid.ofRows
private theorem box27689_14_gram114_left_eq : splitChild? row27689Orientation.signs box27689_14_gram114_run0 0 0 3 7 (109985226354600) false = box27689_14_gram114_left := by decide +kernel

private def box27689_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram114_run0 0 0 3 7 (109985226354600) true).map Grid.toRows)
private def box27689_14_gram114_right : Option (Grid 12) := box27689_14_gram114_rightRows.map Grid.ofRows
private theorem box27689_14_gram114_right_eq : splitChild? row27689Orientation.signs box27689_14_gram114_run0 0 0 3 7 (109985226354600) true = box27689_14_gram114_right := by decide +kernel

private def box27689_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram114_left.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a27382738073a053762132a061756152547153717051218075a3a273827352738073a05353717051327075a353717051503175a3a073537143a7a38775a3817353717031))).map Grid.toRows)
private def box27689_14_gram115_run0 : Option (Grid 12) := box27689_14_gram115_run0Rows.map Grid.ofRows
private theorem box27689_14_gram115_run0_eq : (box27689_14_gram114_left.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a27382738073a053762132a061756152547153717051218075a3a273827352738073a05353717051327075a353717051503175a3a073537143a7a38775a3817353717031)) = box27689_14_gram115_run0 := by decide +kernel

private def box27689_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_run0.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a2738273))).map Grid.toRows)
private def box27689_14_gram115_run32 : Option (Grid 12) := box27689_14_gram115_run32Rows.map Grid.ofRows
private theorem box27689_14_gram115_run32_eq : (box27689_14_gram115_run0.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a2738273)) = box27689_14_gram115_run32 := by decide +kernel

private def box27689_14_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_run32.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953))).map Grid.toRows)
private def box27689_14_gram115_run64 : Option (Grid 12) := box27689_14_gram115_run64Rows.map Grid.ofRows
private theorem box27689_14_gram115_run64_eq : (box27689_14_gram115_run32.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953)) = box27689_14_gram115_run64 := by decide +kernel

private def box27689_14_gram115_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_run64.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375))).map Grid.toRows)
private def box27689_14_gram115_run96 : Option (Grid 12) := box27689_14_gram115_run96Rows.map Grid.ofRows
private theorem box27689_14_gram115_run96_eq : (box27689_14_gram115_run64.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375)) = box27689_14_gram115_run96 := by decide +kernel

private def box27689_14_gram115_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_run96.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0))).map Grid.toRows)
private def box27689_14_gram115_run128 : Option (Grid 12) := box27689_14_gram115_run128Rows.map Grid.ofRows
private theorem box27689_14_gram115_run128_eq : (box27689_14_gram115_run96.bind (run row27689Orientation.signs 32 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0)) = box27689_14_gram115_run128 := by decide +kernel

private def box27689_14_gram115_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_run128.bind (run row27689Orientation.signs 11 0x3287b1868675617586b485b4b084b174807370b2b281))).map Grid.toRows)
private def box27689_14_gram115_run160 : Option (Grid 12) := box27689_14_gram115_run160Rows.map Grid.ofRows
private theorem box27689_14_gram115_run160_eq : (box27689_14_gram115_run128.bind (run row27689Orientation.signs 11 0x3287b1868675617586b485b4b084b174807370b2b281)) = box27689_14_gram115_run160 := by decide +kernel

private theorem box27689_14_gram115_run : box27689_14_gram114_left.bind (run row27689Orientation.signs 171 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a27382738073a053762132a061756152547153717051218075a3a273827352738073a05353717051327075a353717051503175a3a073537143a7a38775a3817353717031) = box27689_14_gram115_run160 :=
  run_from_eq row27689Orientation.signs 32 139 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a27382738073a053762132a061756152547153717051218075a3a273827352738073a05353717051327075a353717051503175a3a073537143a7a38775a3817353717031 box27689_14_gram115_run0_eq (run_from_eq row27689Orientation.signs 32 107 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a2738273 box27689_14_gram115_run32_eq (run_from_eq row27689Orientation.signs 32 75 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953 box27689_14_gram115_run64_eq (run_from_eq row27689Orientation.signs 32 43 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375 box27689_14_gram115_run96_eq (run_from_eq row27689Orientation.signs 32 11 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0 box27689_14_gram115_run128_eq (box27689_14_gram115_run160_eq)))))

private def box27689_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram115_run160 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27689_14_gram115_left : Option (Grid 12) := box27689_14_gram115_leftRows.map Grid.ofRows
private theorem box27689_14_gram115_left_eq : splitChild? row27689Orientation.signs box27689_14_gram115_run160 0 0 1 7 (-61216553046243) false = box27689_14_gram115_left := by decide +kernel

private def box27689_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram115_run160 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27689_14_gram115_right : Option (Grid 12) := box27689_14_gram115_rightRows.map Grid.ofRows
private theorem box27689_14_gram115_right_eq : splitChild? row27689Orientation.signs box27689_14_gram115_run160 0 0 1 7 (-61216553046243) true = box27689_14_gram115_right := by decide +kernel

private def box27689_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_14_gram116_run0 : Option (Grid 12) := box27689_14_gram116_run0Rows.map Grid.ofRows
private theorem box27689_14_gram116_run0_eq : (box27689_14_gram115_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_14_gram116_run0 := by decide +kernel

private theorem box27689_14_gram116_run : box27689_14_gram115_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_14_gram116_run0 :=
  box27689_14_gram116_run0_eq

def box27689_14_gram116 : Tree 12 := .close 1 0x7531
private theorem box27689_14_gram116_checked : box27689_14_gram116.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram116_run (by decide +kernel)

private def box27689_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram115_right.bind (run row27689Orientation.signs 5 0xb072b781b26170512130))).map Grid.toRows)
private def box27689_14_gram117_run0 : Option (Grid 12) := box27689_14_gram117_run0Rows.map Grid.ofRows
private theorem box27689_14_gram117_run0_eq : (box27689_14_gram115_right.bind (run row27689Orientation.signs 5 0xb072b781b26170512130)) = box27689_14_gram117_run0 := by decide +kernel

private theorem box27689_14_gram117_run : box27689_14_gram115_right.bind (run row27689Orientation.signs 5 0xb072b781b26170512130) = box27689_14_gram117_run0 :=
  box27689_14_gram117_run0_eq

def box27689_14_gram117 : Tree 12 := .close 5 0xb072b781b26170512130
private theorem box27689_14_gram117_checked : box27689_14_gram117.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram117_run (by decide +kernel)

def box27689_14_gram115 : Tree 12 := .split 171 0x3287b1868675617586b485b4b084b174807370b2b281b2618261762132a0b4902130b7a864b7a2873287b576ba8576856485b1756175b584b184b08475a3ba938573b07286b1857154715371b26182614031762132a0b4902180a940b7a884a7b576ba857685b375b1756175b084ba93b193a27382738073b07286b1b2614351705140318621762132a0b4902180b7a8b576ba85b375b175617575a3ba93b193b083b5738573a2738273a453a053b07254715371b26143517051762132a02180a940b576b375b175617575a3b193a27382738073a953a453a053914385715471537170514031762132a0218095b7b576b375617575a3b573a27382738073537143517051762132a02180b576b375617575a3a27382738073a053762132a061756152547153717051218075a3a273827352738073a05353717051327075a353717051503175a3a073537143a7a38775a3817353717031 1 7 (-61216553046243) box27689_14_gram116 box27689_14_gram117
private theorem box27689_14_gram115_checked : box27689_14_gram115.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram115_run box27689_14_gram115_left_eq box27689_14_gram115_right_eq box27689_14_gram116_checked box27689_14_gram117_checked

private def box27689_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram114_right.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_14_gram118_run0 : Option (Grid 12) := box27689_14_gram118_run0Rows.map Grid.ofRows
private theorem box27689_14_gram118_run0_eq : (box27689_14_gram114_right.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_14_gram118_run0 := by decide +kernel

private theorem box27689_14_gram118_run : box27689_14_gram114_right.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_14_gram118_run0 :=
  box27689_14_gram118_run0_eq

def box27689_14_gram118 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_14_gram118_checked : box27689_14_gram118.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram118_run (by decide +kernel)

def box27689_14_gram114 : Tree 12 := .split 10 0x75a375a1a187a087807350434371827132717031 3 7 (109985226354600) box27689_14_gram115 box27689_14_gram118
private theorem box27689_14_gram114_checked : box27689_14_gram114.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram114_run box27689_14_gram114_left_eq box27689_14_gram114_right_eq box27689_14_gram115_checked box27689_14_gram118_checked

private def box27689_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram113_right.bind (run row27689Orientation.signs 5 0x75a33270547175417031))).map Grid.toRows)
private def box27689_14_gram119_run0 : Option (Grid 12) := box27689_14_gram119_run0Rows.map Grid.ofRows
private theorem box27689_14_gram119_run0_eq : (box27689_14_gram113_right.bind (run row27689Orientation.signs 5 0x75a33270547175417031)) = box27689_14_gram119_run0 := by decide +kernel

private theorem box27689_14_gram119_run : box27689_14_gram113_right.bind (run row27689Orientation.signs 5 0x75a33270547175417031) = box27689_14_gram119_run0 :=
  box27689_14_gram119_run0_eq

private def box27689_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram119_run0 0 0 3 7 (109985226354600) false).map Grid.toRows)
private def box27689_14_gram119_left : Option (Grid 12) := box27689_14_gram119_leftRows.map Grid.ofRows
private theorem box27689_14_gram119_left_eq : splitChild? row27689Orientation.signs box27689_14_gram119_run0 0 0 3 7 (109985226354600) false = box27689_14_gram119_left := by decide +kernel

private def box27689_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram119_run0 0 0 3 7 (109985226354600) true).map Grid.toRows)
private def box27689_14_gram119_right : Option (Grid 12) := box27689_14_gram119_rightRows.map Grid.ofRows
private theorem box27689_14_gram119_right_eq : splitChild? row27689Orientation.signs box27689_14_gram119_run0 0 0 3 7 (109985226354600) true = box27689_14_gram119_right := by decide +kernel

private def box27689_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram119_left.bind (run row27689Orientation.signs 8 0xb193914343a7a451a3878273a1733270))).map Grid.toRows)
private def box27689_14_gram120_run0 : Option (Grid 12) := box27689_14_gram120_run0Rows.map Grid.ofRows
private theorem box27689_14_gram120_run0_eq : (box27689_14_gram119_left.bind (run row27689Orientation.signs 8 0xb193914343a7a451a3878273a1733270)) = box27689_14_gram120_run0 := by decide +kernel

private theorem box27689_14_gram120_run : box27689_14_gram119_left.bind (run row27689Orientation.signs 8 0xb193914343a7a451a3878273a1733270) = box27689_14_gram120_run0 :=
  box27689_14_gram120_run0_eq

private def box27689_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram120_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram120_left : Option (Grid 12) := box27689_14_gram120_leftRows.map Grid.ofRows
private theorem box27689_14_gram120_left_eq : splitChild? row27689Orientation.signs box27689_14_gram120_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram120_left := by decide +kernel

private def box27689_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram120_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram120_right : Option (Grid 12) := box27689_14_gram120_rightRows.map Grid.ofRows
private theorem box27689_14_gram120_right_eq : splitChild? row27689Orientation.signs box27689_14_gram120_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram120_right := by decide +kernel

private def box27689_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram120_left.bind (run row27689Orientation.signs 32 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781b3715371705176212180b176b175617575a3b083b5735371827176212180617575a3537182714031218061a5b37575a3a1738173807350735371437182717031))).map Grid.toRows)
private def box27689_14_gram121_run0 : Option (Grid 12) := box27689_14_gram121_run0Rows.map Grid.ofRows
private theorem box27689_14_gram121_run0_eq : (box27689_14_gram120_left.bind (run row27689Orientation.signs 32 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781b3715371705176212180b176b175617575a3b083b5735371827176212180617575a3537182714031218061a5b37575a3a1738173807350735371437182717031)) = box27689_14_gram121_run0 := by decide +kernel

private def box27689_14_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram121_run0.bind (run row27689Orientation.signs 20 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781))).map Grid.toRows)
private def box27689_14_gram121_run32 : Option (Grid 12) := box27689_14_gram121_run32Rows.map Grid.ofRows
private theorem box27689_14_gram121_run32_eq : (box27689_14_gram121_run0.bind (run row27689Orientation.signs 20 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781)) = box27689_14_gram121_run32 := by decide +kernel

private theorem box27689_14_gram121_run : box27689_14_gram120_left.bind (run row27689Orientation.signs 52 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781b3715371705176212180b176b175617575a3b083b5735371827176212180617575a3537182714031218061a5b37575a3a1738173807350735371437182717031) = box27689_14_gram121_run32 :=
  run_from_eq row27689Orientation.signs 32 20 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781b3715371705176212180b176b175617575a3b083b5735371827176212180617575a3537182714031218061a5b37575a3a1738173807350735371437182717031 box27689_14_gram121_run0_eq (box27689_14_gram121_run32_eq)

def box27689_14_gram121 : Tree 12 := .close 52 0xb481b49040b9b1766175b094b193b072b781b481b371b26176212180b176617575a3b1938073b781b3715371705176212180b176b175617575a3b083b5735371827176212180617575a3537182714031218061a5b37575a3a1738173807350735371437182717031
private theorem box27689_14_gram121_checked : box27689_14_gram121.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram121_run (by decide +kernel)

private def box27689_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram120_right.bind (run row27689Orientation.signs 4 0x8031817481738073))).map Grid.toRows)
private def box27689_14_gram122_run0 : Option (Grid 12) := box27689_14_gram122_run0Rows.map Grid.ofRows
private theorem box27689_14_gram122_run0_eq : (box27689_14_gram120_right.bind (run row27689Orientation.signs 4 0x8031817481738073)) = box27689_14_gram122_run0 := by decide +kernel

private theorem box27689_14_gram122_run : box27689_14_gram120_right.bind (run row27689Orientation.signs 4 0x8031817481738073) = box27689_14_gram122_run0 :=
  box27689_14_gram122_run0_eq

def box27689_14_gram122 : Tree 12 := .close 4 0x8031817481738073
private theorem box27689_14_gram122_checked : box27689_14_gram122.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram122_run (by decide +kernel)

def box27689_14_gram120 : Tree 12 := .split 8 0xb193914343a7a451a3878273a1733270 1 7 (-39591092521221) box27689_14_gram121 box27689_14_gram122
private theorem box27689_14_gram120_checked : box27689_14_gram120.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram120_run box27689_14_gram120_left_eq box27689_14_gram120_right_eq box27689_14_gram121_checked box27689_14_gram122_checked

private def box27689_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram119_right.bind (run row27689Orientation.signs 19 0x75a3405150315371a05175a354a3a4712130b3975487a387a187857382738173807350734371))).map Grid.toRows)
private def box27689_14_gram123_run0 : Option (Grid 12) := box27689_14_gram123_run0Rows.map Grid.ofRows
private theorem box27689_14_gram123_run0_eq : (box27689_14_gram119_right.bind (run row27689Orientation.signs 19 0x75a3405150315371a05175a354a3a4712130b3975487a387a187857382738173807350734371)) = box27689_14_gram123_run0 := by decide +kernel

private theorem box27689_14_gram123_run : box27689_14_gram119_right.bind (run row27689Orientation.signs 19 0x75a3405150315371a05175a354a3a4712130b3975487a387a187857382738173807350734371) = box27689_14_gram123_run0 :=
  box27689_14_gram123_run0_eq

private def box27689_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram123_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram123_left : Option (Grid 12) := box27689_14_gram123_leftRows.map Grid.ofRows
private theorem box27689_14_gram123_left_eq : splitChild? row27689Orientation.signs box27689_14_gram123_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram123_left := by decide +kernel

private def box27689_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram123_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram123_right : Option (Grid 12) := box27689_14_gram123_rightRows.map Grid.ofRows
private theorem box27689_14_gram123_right_eq : splitChild? row27689Orientation.signs box27689_14_gram123_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram123_right := by decide +kernel

private def box27689_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram123_left.bind (run row27689Orientation.signs 32 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753a453984391438471537182714351a0517051405195415431503176212180a9409840a18761a575a354a3a1738173a07380739143537143718271705170312180))).map Grid.toRows)
private def box27689_14_gram124_run0 : Option (Grid 12) := box27689_14_gram124_run0Rows.map Grid.ofRows
private theorem box27689_14_gram124_run0_eq : (box27689_14_gram123_left.bind (run row27689Orientation.signs 32 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753a453984391438471537182714351a0517051405195415431503176212180a9409840a18761a575a354a3a1738173a07380739143537143718271705170312180)) = box27689_14_gram124_run0 := by decide +kernel

private def box27689_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram124_run0.bind (run row27689Orientation.signs 21 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753))).map Grid.toRows)
private def box27689_14_gram124_run32 : Option (Grid 12) := box27689_14_gram124_run32Rows.map Grid.ofRows
private theorem box27689_14_gram124_run32_eq : (box27689_14_gram124_run0.bind (run row27689Orientation.signs 21 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753)) = box27689_14_gram124_run32 := by decide +kernel

private theorem box27689_14_gram124_run : box27689_14_gram123_left.bind (run row27689Orientation.signs 53 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753a453984391438471537182714351a0517051405195415431503176212180a9409840a18761a575a354a3a1738173a07380739143537143718271705170312180) = box27689_14_gram124_run32 :=
  run_from_eq row27689Orientation.signs 32 21 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753a453984391438471537182714351a0517051405195415431503176212180a9409840a18761a575a354a3a1738173a07380739143537143718271705170312180 box27689_14_gram124_run0_eq (box27689_14_gram124_run32_eq)

def box27689_14_gram124 : Tree 12 := .close 53 0x758385b995b7b57695a375a3b5939873975395718571537176212180a9409740617595a375a380739753a453984391438471537182714351a0517051405195415431503176212180a9409840a18761a575a354a3a1738173a07380739143537143718271705170312180
private theorem box27689_14_gram124_checked : box27689_14_gram124.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram124_run (by decide +kernel)

private def box27689_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram123_right.bind (run row27689Orientation.signs 3 0x803181748173))).map Grid.toRows)
private def box27689_14_gram125_run0 : Option (Grid 12) := box27689_14_gram125_run0Rows.map Grid.ofRows
private theorem box27689_14_gram125_run0_eq : (box27689_14_gram123_right.bind (run row27689Orientation.signs 3 0x803181748173)) = box27689_14_gram125_run0 := by decide +kernel

private theorem box27689_14_gram125_run : box27689_14_gram123_right.bind (run row27689Orientation.signs 3 0x803181748173) = box27689_14_gram125_run0 :=
  box27689_14_gram125_run0_eq

def box27689_14_gram125 : Tree 12 := .close 3 0x803181748173
private theorem box27689_14_gram125_checked : box27689_14_gram125.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram125_run (by decide +kernel)

def box27689_14_gram123 : Tree 12 := .split 19 0x75a3405150315371a05175a354a3a4712130b3975487a387a187857382738173807350734371 1 7 (-39591092521221) box27689_14_gram124 box27689_14_gram125
private theorem box27689_14_gram123_checked : box27689_14_gram123.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram123_run box27689_14_gram123_left_eq box27689_14_gram123_right_eq box27689_14_gram124_checked box27689_14_gram125_checked

def box27689_14_gram119 : Tree 12 := .split 5 0x75a33270547175417031 3 7 (109985226354600) box27689_14_gram120 box27689_14_gram123
private theorem box27689_14_gram119_checked : box27689_14_gram119.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram119_run box27689_14_gram119_left_eq box27689_14_gram119_right_eq box27689_14_gram120_checked box27689_14_gram123_checked

def box27689_14_gram113 : Tree 12 := .split 1 0xa387 1 7 (-50403822783732) box27689_14_gram114 box27689_14_gram119
theorem box27689_14_gram113_checked : box27689_14_gram113.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram113_run box27689_14_gram113_left_eq box27689_14_gram113_right_eq box27689_14_gram114_checked box27689_14_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
