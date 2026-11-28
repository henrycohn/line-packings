module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram891_right.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_29_gram903_run0 : Option (Grid 12) := box27686_29_gram903_run0Rows.map Grid.ofRows
private theorem box27686_29_gram903_run0_eq : (box27686_29_gram891_right.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_29_gram903_run0 := by decide +kernel

private theorem box27686_29_gram903_run : box27686_29_gram891_right.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_29_gram903_run0 :=
  box27686_29_gram903_run0_eq

private def box27686_29_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram903_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram903_left : Option (Grid 12) := box27686_29_gram903_leftRows.map Grid.ofRows
private theorem box27686_29_gram903_left_eq : splitChild? row27686Orientation.signs box27686_29_gram903_run0 0 0 1 10 (130234901195555) false = box27686_29_gram903_left := by decide +kernel

private def box27686_29_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram903_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram903_right : Option (Grid 12) := box27686_29_gram903_rightRows.map Grid.ofRows
private theorem box27686_29_gram903_right_eq : splitChild? row27686Orientation.signs box27686_29_gram903_run0 0 0 1 10 (130234901195555) true = box27686_29_gram903_right := by decide +kernel

private def box27686_29_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram903_left.bind (run row27686Orientation.signs 23 0x984090a38493a983a94098408073632087a3605284715371a34184a7a67587a35273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram904_run0 : Option (Grid 12) := box27686_29_gram904_run0Rows.map Grid.ofRows
private theorem box27686_29_gram904_run0_eq : (box27686_29_gram903_left.bind (run row27686Orientation.signs 23 0x984090a38493a983a94098408073632087a3605284715371a34184a7a67587a35273a073507387a175a1a471a371)) = box27686_29_gram904_run0 := by decide +kernel

private theorem box27686_29_gram904_run : box27686_29_gram903_left.bind (run row27686Orientation.signs 23 0x984090a38493a983a94098408073632087a3605284715371a34184a7a67587a35273a073507387a175a1a471a371) = box27686_29_gram904_run0 :=
  box27686_29_gram904_run0_eq

private def box27686_29_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram904_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram904_left : Option (Grid 12) := box27686_29_gram904_leftRows.map Grid.ofRows
private theorem box27686_29_gram904_left_eq : splitChild? row27686Orientation.signs box27686_29_gram904_run0 0 0 3 7 (3761456756494) false = box27686_29_gram904_left := by decide +kernel

private def box27686_29_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram904_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram904_right : Option (Grid 12) := box27686_29_gram904_rightRows.map Grid.ofRows
private theorem box27686_29_gram904_right_eq : splitChild? row27686Orientation.signs box27686_29_gram904_run0 0 0 3 7 (3761456756494) true = box27686_29_gram904_right := by decide +kernel

private def box27686_29_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram904_left.bind (run row27686Orientation.signs 32 0x61a58273a653635232105273217332102173321021739840321021738073847132108173217387a132108173217387a1321081732173537140313270a94087a375a390a38493a983a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram905_run0 : Option (Grid 12) := box27686_29_gram905_run0Rows.map Grid.ofRows
private theorem box27686_29_gram905_run0_eq : (box27686_29_gram904_left.bind (run row27686Orientation.signs 32 0x61a58273a653635232105273217332102173321021739840321021738073847132108173217387a132108173217387a1321081732173537140313270a94087a375a390a38493a983a073a371537143717031)) = box27686_29_gram905_run0 := by decide +kernel

private def box27686_29_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram905_run0.bind (run row27686Orientation.signs 9 0x61a58273a653635232105273217332102173))).map Grid.toRows)
private def box27686_29_gram905_run32 : Option (Grid 12) := box27686_29_gram905_run32Rows.map Grid.ofRows
private theorem box27686_29_gram905_run32_eq : (box27686_29_gram905_run0.bind (run row27686Orientation.signs 9 0x61a58273a653635232105273217332102173)) = box27686_29_gram905_run32 := by decide +kernel

private theorem box27686_29_gram905_run : box27686_29_gram904_left.bind (run row27686Orientation.signs 41 0x61a58273a653635232105273217332102173321021739840321021738073847132108173217387a132108173217387a1321081732173537140313270a94087a375a390a38493a983a073a371537143717031) = box27686_29_gram905_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a58273a653635232105273217332102173321021739840321021738073847132108173217387a132108173217387a1321081732173537140313270a94087a375a390a38493a983a073a371537143717031 box27686_29_gram905_run0_eq (box27686_29_gram905_run32_eq)

private def box27686_29_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram905_run32 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram905_left : Option (Grid 12) := box27686_29_gram905_leftRows.map Grid.ofRows
private theorem box27686_29_gram905_left_eq : splitChild? row27686Orientation.signs box27686_29_gram905_run32 0 0 1 7 (-79952770717216) false = box27686_29_gram905_left := by decide +kernel

private def box27686_29_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram905_run32 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram905_right : Option (Grid 12) := box27686_29_gram905_rightRows.map Grid.ofRows
private theorem box27686_29_gram905_right_eq : splitChild? row27686Orientation.signs box27686_29_gram905_run32 0 0 1 7 (-79952770717216) true = box27686_29_gram905_right := by decide +kernel

private def box27686_29_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram905_left.bind (run row27686Orientation.signs 31 0x529696a5957492a3a6939783a27352739562635296713270a94096b897a387a392a3a983a2735273a0737653914375a1a4715471a3716371537170318621))).map Grid.toRows)
private def box27686_29_gram906_run0 : Option (Grid 12) := box27686_29_gram906_run0Rows.map Grid.ofRows
private theorem box27686_29_gram906_run0_eq : (box27686_29_gram905_left.bind (run row27686Orientation.signs 31 0x529696a5957492a3a6939783a27352739562635296713270a94096b897a387a392a3a983a2735273a0737653914375a1a4715471a3716371537170318621)) = box27686_29_gram906_run0 := by decide +kernel

private theorem box27686_29_gram906_run : box27686_29_gram905_left.bind (run row27686Orientation.signs 31 0x529696a5957492a3a6939783a27352739562635296713270a94096b897a387a392a3a983a2735273a0737653914375a1a4715471a3716371537170318621) = box27686_29_gram906_run0 :=
  box27686_29_gram906_run0_eq

def box27686_29_gram906 : Tree 12 := .close 31 0x529696a5957492a3a6939783a27352739562635296713270a94096b897a387a392a3a983a2735273a0737653914375a1a4715471a3716371537170318621
private theorem box27686_29_gram906_checked : box27686_29_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram906_run (by decide +kernel)

private def box27686_29_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram905_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27352739543956263529671547163715371973192a03270a94096b875a390a3a983a2735273a0737653914375a1a471a3715371437170318621))).map Grid.toRows)
private def box27686_29_gram907_run0 : Option (Grid 12) := box27686_29_gram907_run0Rows.map Grid.ofRows
private theorem box27686_29_gram907_run0_eq : (box27686_29_gram905_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27352739543956263529671547163715371973192a03270a94096b875a390a3a983a2735273a0737653914375a1a471a3715371437170318621)) = box27686_29_gram907_run0 := by decide +kernel

private def box27686_29_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram907_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_29_gram907_run32 : Option (Grid 12) := box27686_29_gram907_run32Rows.map Grid.ofRows
private theorem box27686_29_gram907_run32_eq : (box27686_29_gram907_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_29_gram907_run32 := by decide +kernel

private theorem box27686_29_gram907_run : box27686_29_gram905_right.bind (run row27686Orientation.signs 33 0x529696a592a3a693a27352739543956263529671547163715371973192a03270a94096b875a390a3a983a2735273a0737653914375a1a471a3715371437170318621) = box27686_29_gram907_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a592a3a693a27352739543956263529671547163715371973192a03270a94096b875a390a3a983a2735273a0737653914375a1a471a3715371437170318621 box27686_29_gram907_run0_eq (box27686_29_gram907_run32_eq)

def box27686_29_gram907 : Tree 12 := .close 33 0x529696a592a3a693a27352739543956263529671547163715371973192a03270a94096b875a390a3a983a2735273a0737653914375a1a471a3715371437170318621
private theorem box27686_29_gram907_checked : box27686_29_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram907_run (by decide +kernel)

def box27686_29_gram905 : Tree 12 := .split 41 0x61a58273a653635232105273217332102173321021739840321021738073847132108173217387a132108173217387a1321081732173537140313270a94087a375a390a38493a983a073a371537143717031 1 7 (-79952770717216) box27686_29_gram906 box27686_29_gram907
private theorem box27686_29_gram905_checked : box27686_29_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram904_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram905_run box27686_29_gram905_left_eq box27686_29_gram905_right_eq box27686_29_gram906_checked box27686_29_gram907_checked

private def box27686_29_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram904_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740914061a590a3827381738073a6537653635287a195718471a940914092a352738173217397314031327097a387a38493a983a273a0739143a371637143717031))).map Grid.toRows)
private def box27686_29_gram908_run0 : Option (Grid 12) := box27686_29_gram908_run0Rows.map Grid.ofRows
private theorem box27686_29_gram908_run0_eq : (box27686_29_gram904_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740914061a590a3827381738073a6537653635287a195718471a940914092a352738173217397314031327097a387a38493a983a273a0739143a371637143717031)) = box27686_29_gram908_run0 := by decide +kernel

private def box27686_29_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram908_run0.bind (run row27686Orientation.signs 20 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740))).map Grid.toRows)
private def box27686_29_gram908_run32 : Option (Grid 12) := box27686_29_gram908_run32Rows.map Grid.ofRows
private theorem box27686_29_gram908_run32_eq : (box27686_29_gram908_run0.bind (run row27686Orientation.signs 20 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740)) = box27686_29_gram908_run32 := by decide +kernel

private theorem box27686_29_gram908_run : box27686_29_gram904_right.bind (run row27686Orientation.signs 52 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740914061a590a3827381738073a6537653635287a195718471a940914092a352738173217397314031327097a387a38493a983a273a0739143a371637143717031) = box27686_29_gram908_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740914061a590a3827381738073a6537653635287a195718471a940914092a352738173217397314031327097a387a38493a983a273a0739143a371637143717031 box27686_29_gram908_run0_eq (box27686_29_gram908_run32_eq)

def box27686_29_gram908 : Tree 12 := .close 52 0x529696a5a693956296b8984086b996b896a39671769286b996b896718471862192a0a94098409740914061a590a3827381738073a6537653635287a195718471a940914092a352738173217397314031327097a387a38493a983a273a0739143a371637143717031
private theorem box27686_29_gram908_checked : box27686_29_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram904_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram908_run (by decide +kernel)

def box27686_29_gram904 : Tree 12 := .split 23 0x984090a38493a983a94098408073632087a3605284715371a34184a7a67587a35273a073507387a175a1a471a371 3 7 (3761456756494) box27686_29_gram905 box27686_29_gram908
private theorem box27686_29_gram904_checked : box27686_29_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram904_run box27686_29_gram904_left_eq box27686_29_gram904_right_eq box27686_29_gram905_checked box27686_29_gram908_checked

private def box27686_29_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram903_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507375a1a471a371))).map Grid.toRows)
private def box27686_29_gram909_run0 : Option (Grid 12) := box27686_29_gram909_run0Rows.map Grid.ofRows
private theorem box27686_29_gram909_run0_eq : (box27686_29_gram903_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507375a1a471a371)) = box27686_29_gram909_run0 := by decide +kernel

private theorem box27686_29_gram909_run : box27686_29_gram903_right.bind (run row27686Orientation.signs 9 0x6320605284a787a35273507375a1a471a371) = box27686_29_gram909_run0 :=
  box27686_29_gram909_run0_eq

private def box27686_29_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram909_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram909_left : Option (Grid 12) := box27686_29_gram909_leftRows.map Grid.ofRows
private theorem box27686_29_gram909_left_eq : splitChild? row27686Orientation.signs box27686_29_gram909_run0 0 0 3 7 (3761456756494) false = box27686_29_gram909_left := by decide +kernel

private def box27686_29_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram909_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram909_right : Option (Grid 12) := box27686_29_gram909_rightRows.map Grid.ofRows
private theorem box27686_29_gram909_right_eq : splitChild? row27686Orientation.signs box27686_29_gram909_run0 0 0 3 7 (3761456756494) true = box27686_29_gram909_right := by decide +kernel

private def box27686_29_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram909_left.bind (run row27686Orientation.signs 16 0x635287a15371a9404031327087a375a35273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram910_run0 : Option (Grid 12) := box27686_29_gram910_run0Rows.map Grid.ofRows
private theorem box27686_29_gram910_run0_eq : (box27686_29_gram909_left.bind (run row27686Orientation.signs 16 0x635287a15371a9404031327087a375a35273a0739143a3715371437170313270)) = box27686_29_gram910_run0 := by decide +kernel

private theorem box27686_29_gram910_run : box27686_29_gram909_left.bind (run row27686Orientation.signs 16 0x635287a15371a9404031327087a375a35273a0739143a3715371437170313270) = box27686_29_gram910_run0 :=
  box27686_29_gram910_run0_eq

private def box27686_29_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram910_run0 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram910_left : Option (Grid 12) := box27686_29_gram910_leftRows.map Grid.ofRows
private theorem box27686_29_gram910_left_eq : splitChild? row27686Orientation.signs box27686_29_gram910_run0 0 0 1 7 (-79952770717216) false = box27686_29_gram910_left := by decide +kernel

private def box27686_29_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram910_run0 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram910_right : Option (Grid 12) := box27686_29_gram910_rightRows.map Grid.ofRows
private theorem box27686_29_gram910_right_eq : splitChild? row27686Orientation.signs box27686_29_gram910_run0 0 0 1 7 (-79952770717216) true = box27686_29_gram910_right := by decide +kernel

private def box27686_29_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram910_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653635287a182a1967140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653763275a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_29_gram911_run0 : Option (Grid 12) := box27686_29_gram911_run0Rows.map Grid.ofRows
private theorem box27686_29_gram911_run0_eq : (box27686_29_gram910_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653635287a182a1967140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653763275a1a4718471a37163715371437197317031)) = box27686_29_gram911_run0 := by decide +kernel

private def box27686_29_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram911_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653))).map Grid.toRows)
private def box27686_29_gram911_run32 : Option (Grid 12) := box27686_29_gram911_run32Rows.map Grid.ofRows
private theorem box27686_29_gram911_run32_eq : (box27686_29_gram911_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653)) = box27686_29_gram911_run32 := by decide +kernel

private theorem box27686_29_gram911_run : box27686_29_gram910_left.bind (run row27686Orientation.signs 54 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653635287a182a1967140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653763275a1a4718471a37163715371437197317031) = box27686_29_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653635287a182a1967140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653763275a1a4718471a37163715371437197317031 box27686_29_gram911_run0_eq (box27686_29_gram911_run32_eq)

def box27686_29_gram911 : Tree 12 := .close 54 0x63b8b39898b698739673635276325371862176216321974086b961a596a390a398738273527381732173a653635287a182a1967140313270a9409840974061a5a67587a375a390a3a273527381732173a0738073a6537653763275a1a4718471a37163715371437197317031
private theorem box27686_29_gram911_checked : box27686_29_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram911_run (by decide +kernel)

private def box27686_29_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram910_right.bind (run row27686Orientation.signs 32 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671637153717051973140313270a940984061a5a67587a375a390a3a273527381732173a07380735073a65376539143763287a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_29_gram912_run0 : Option (Grid 12) := box27686_29_gram912_run0Rows.map Grid.ofRows
private theorem box27686_29_gram912_run0_eq : (box27686_29_gram910_right.bind (run row27686Orientation.signs 32 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671637153717051973140313270a940984061a5a67587a375a390a3a273527381732173a07380735073a65376539143763287a175a1a4718471a371537143717031)) = box27686_29_gram912_run0 := by decide +kernel

private def box27686_29_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram912_run0.bind (run row27686Orientation.signs 28 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671))).map Grid.toRows)
private def box27686_29_gram912_run32 : Option (Grid 12) := box27686_29_gram912_run32Rows.map Grid.ofRows
private theorem box27686_29_gram912_run32_eq : (box27686_29_gram912_run0.bind (run row27686Orientation.signs 28 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671)) = box27686_29_gram912_run32 := by decide +kernel

private theorem box27686_29_gram912_run : box27686_29_gram910_right.bind (run row27686Orientation.signs 60 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671637153717051973140313270a940984061a5a67587a375a390a3a273527381732173a07380735073a65376539143763287a175a1a4718471a371537143717031) = box27686_29_gram912_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671637153717051973140313270a940984061a5a67587a375a390a3a273527381732173a07380735073a65376539143763287a175a1a4718471a371537143717031 box27686_29_gram912_run0_eq (box27686_29_gram912_run32_eq)

def box27686_29_gram912 : Tree 12 := .close 60 0x96b898b6987396529571862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671637153717051973140313270a940984061a5a67587a375a390a3a273527381732173a07380735073a65376539143763287a175a1a4718471a371537143717031
private theorem box27686_29_gram912_checked : box27686_29_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram912_run (by decide +kernel)

def box27686_29_gram910 : Tree 12 := .split 16 0x635287a15371a9404031327087a375a35273a0739143a3715371437170313270 1 7 (-79952770717216) box27686_29_gram911 box27686_29_gram912
private theorem box27686_29_gram910_checked : box27686_29_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram910_run box27686_29_gram910_left_eq box27686_29_gram910_right_eq box27686_29_gram911_checked box27686_29_gram912_checked

private def box27686_29_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram909_right.bind (run row27686Orientation.signs 10 0x87a13270a9405273a07387a375a3a37153717031))).map Grid.toRows)
private def box27686_29_gram913_run0 : Option (Grid 12) := box27686_29_gram913_run0Rows.map Grid.ofRows
private theorem box27686_29_gram913_run0_eq : (box27686_29_gram909_right.bind (run row27686Orientation.signs 10 0x87a13270a9405273a07387a375a3a37153717031)) = box27686_29_gram913_run0 := by decide +kernel

private theorem box27686_29_gram913_run : box27686_29_gram909_right.bind (run row27686Orientation.signs 10 0x87a13270a9405273a07387a375a3a37153717031) = box27686_29_gram913_run0 :=
  box27686_29_gram913_run0_eq

private def box27686_29_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram913_run0 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram913_left : Option (Grid 12) := box27686_29_gram913_leftRows.map Grid.ofRows
private theorem box27686_29_gram913_left_eq : splitChild? row27686Orientation.signs box27686_29_gram913_run0 0 0 1 7 (-79952770717216) false = box27686_29_gram913_left := by decide +kernel

private def box27686_29_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram913_run0 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram913_right : Option (Grid 12) := box27686_29_gram913_rightRows.map Grid.ofRows
private theorem box27686_29_gram913_right_eq : splitChild? row27686Orientation.signs box27686_29_gram913_run0 0 0 1 7 (-79952770717216) true = box27686_29_gram913_right := by decide +kernel

private def box27686_29_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram913_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a596a390a39873827381732173635282a196714031a6213270a9409740981061a5a67597a387a375a3a27352732173a0738073a653765391439043635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram914_run0 : Option (Grid 12) := box27686_29_gram914_run0Rows.map Grid.ofRows
private theorem box27686_29_gram914_run0_eq : (box27686_29_gram913_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a596a390a39873827381732173635282a196714031a6213270a9409740981061a5a67597a387a375a3a27352732173a0738073a653765391439043635275a1a3716371537143717031)) = box27686_29_gram914_run0 := by decide +kernel

private def box27686_29_gram914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram914_run0.bind (run row27686Orientation.signs 13 0x98b698739671862176219740914086b961a596a390a398738273))).map Grid.toRows)
private def box27686_29_gram914_run32 : Option (Grid 12) := box27686_29_gram914_run32Rows.map Grid.ofRows
private theorem box27686_29_gram914_run32_eq : (box27686_29_gram914_run0.bind (run row27686Orientation.signs 13 0x98b698739671862176219740914086b961a596a390a398738273)) = box27686_29_gram914_run32 := by decide +kernel

private theorem box27686_29_gram914_run : box27686_29_gram913_left.bind (run row27686Orientation.signs 45 0x98b698739671862176219740914086b961a596a390a39873827381732173635282a196714031a6213270a9409740981061a5a67597a387a375a3a27352732173a0738073a653765391439043635275a1a3716371537143717031) = box27686_29_gram914_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b698739671862176219740914086b961a596a390a39873827381732173635282a196714031a6213270a9409740981061a5a67597a387a375a3a27352732173a0738073a653765391439043635275a1a3716371537143717031 box27686_29_gram914_run0_eq (box27686_29_gram914_run32_eq)

def box27686_29_gram914 : Tree 12 := .close 45 0x98b698739671862176219740914086b961a596a390a39873827381732173635282a196714031a6213270a9409740981061a5a67597a387a375a3a27352732173a0738073a653765391439043635275a1a3716371537143717031
private theorem box27686_29_gram914_checked : box27686_29_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram913_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram914_run (by decide +kernel)

private def box27686_29_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram913_right.bind (run row27686Orientation.signs 32 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a196715371705197419731503140313270a940984061a5a67587a375a390a3a273527381732173a0738073a65376539143635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram915_run0 : Option (Grid 12) := box27686_29_gram915_run0Rows.map Grid.ofRows
private theorem box27686_29_gram915_run0_eq : (box27686_29_gram913_right.bind (run row27686Orientation.signs 32 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a196715371705197419731503140313270a940984061a5a67587a375a390a3a273527381732173a0738073a65376539143635275a1a4718471a3716371537143717031)) = box27686_29_gram915_run0 := by decide +kernel

private def box27686_29_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram915_run0.bind (run row27686Orientation.signs 29 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671))).map Grid.toRows)
private def box27686_29_gram915_run32 : Option (Grid 12) := box27686_29_gram915_run32Rows.map Grid.ofRows
private theorem box27686_29_gram915_run32_eq : (box27686_29_gram915_run0.bind (run row27686Orientation.signs 29 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a19671)) = box27686_29_gram915_run32 := by decide +kernel

private theorem box27686_29_gram915_run : box27686_29_gram913_right.bind (run row27686Orientation.signs 61 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a196715371705197419731503140313270a940984061a5a67587a375a390a3a273527381732173a0738073a65376539143635275a1a4718471a3716371537143717031) = box27686_29_gram915_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a196715371705197419731503140313270a940984061a5a67587a375a390a3a273527381732173a0738073a65376539143635275a1a4718471a3716371537143717031 box27686_29_gram915_run0_eq (box27686_29_gram915_run32_eq)

def box27686_29_gram915 : Tree 12 := .close 61 0x96b898b69873965295719731862192a0a9409740914086b961a596a375a392a390a39873a2738273527381732173a073a653635287a182a196715371705197419731503140313270a940984061a5a67587a375a390a3a273527381732173a0738073a65376539143635275a1a4718471a3716371537143717031
private theorem box27686_29_gram915_checked : box27686_29_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram913_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram915_run (by decide +kernel)

def box27686_29_gram913 : Tree 12 := .split 10 0x87a13270a9405273a07387a375a3a37153717031 1 7 (-79952770717216) box27686_29_gram914 box27686_29_gram915
private theorem box27686_29_gram913_checked : box27686_29_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram909_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram913_run box27686_29_gram913_left_eq box27686_29_gram913_right_eq box27686_29_gram914_checked box27686_29_gram915_checked

def box27686_29_gram909 : Tree 12 := .split 9 0x6320605284a787a35273507375a1a471a371 3 7 (3761456756494) box27686_29_gram910 box27686_29_gram913
private theorem box27686_29_gram909_checked : box27686_29_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram909_run box27686_29_gram909_left_eq box27686_29_gram909_right_eq box27686_29_gram910_checked box27686_29_gram913_checked

def box27686_29_gram903 : Tree 12 := .split 5 0x40313270537143717031 1 10 (130234901195555) box27686_29_gram904 box27686_29_gram909
theorem box27686_29_gram903_checked : box27686_29_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram891_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram903_run box27686_29_gram903_left_eq box27686_29_gram903_right_eq box27686_29_gram904_checked box27686_29_gram909_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
