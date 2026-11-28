module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1030_right.bind (run row27686Orientation.signs 4 0x92307032a0317031))).map Grid.toRows)
private def box27686_15_gram1138_run0 : Option (Grid 12) := box27686_15_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1138_run0_eq : (box27686_15_gram1030_right.bind (run row27686Orientation.signs 4 0x92307032a0317031)) = box27686_15_gram1138_run0 := by decide +kernel

private theorem box27686_15_gram1138_run : box27686_15_gram1030_right.bind (run row27686Orientation.signs 4 0x92307032a0317031) = box27686_15_gram1138_run0 :=
  box27686_15_gram1138_run0_eq

private def box27686_15_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1138_run0 0 0 3 7 (39420056558376) false).map Grid.toRows)
private def box27686_15_gram1138_left : Option (Grid 12) := box27686_15_gram1138_leftRows.map Grid.ofRows
private theorem box27686_15_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1138_run0 0 0 3 7 (39420056558376) false = box27686_15_gram1138_left := by decide +kernel

private def box27686_15_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1138_run0 0 0 3 7 (39420056558376) true).map Grid.toRows)
private def box27686_15_gram1138_right : Option (Grid 12) := box27686_15_gram1138_rightRows.map Grid.ofRows
private theorem box27686_15_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1138_run0 0 0 3 7 (39420056558376) true = box27686_15_gram1138_right := by decide +kernel

private def box27686_15_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1138_left.bind (run row27686Orientation.signs 32 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273a07287a1a37153714371a0317031403143a781a787a375a371a36372a471a37132a071a3a273a07287a1a371a031703132a071a3a273a173a072a37170313270))).map Grid.toRows)
private def box27686_15_gram1139_run0 : Option (Grid 12) := box27686_15_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1139_run0_eq : (box27686_15_gram1138_left.bind (run row27686Orientation.signs 32 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273a07287a1a37153714371a0317031403143a781a787a375a371a36372a471a37132a071a3a273a07287a1a371a031703132a071a3a273a173a072a37170313270)) = box27686_15_gram1139_run0 := by decide +kernel

private def box27686_15_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1139_run0.bind (run row27686Orientation.signs 15 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273))).map Grid.toRows)
private def box27686_15_gram1139_run32 : Option (Grid 12) := box27686_15_gram1139_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1139_run32_eq : (box27686_15_gram1139_run0.bind (run row27686Orientation.signs 15 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273)) = box27686_15_gram1139_run32 := by decide +kernel

private theorem box27686_15_gram1139_run : box27686_15_gram1138_left.bind (run row27686Orientation.signs 47 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273a07287a1a37153714371a0317031403143a781a787a375a371a36372a471a37132a071a3a273a07287a1a371a031703132a071a3a273a173a072a37170313270) = box27686_15_gram1139_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273a07287a1a37153714371a0317031403143a781a787a375a371a36372a471a37132a071a3a273a07287a1a371a031703132a071a3a273a173a072a37170313270 box27686_15_gram1139_run0_eq (box27686_15_gram1139_run32_eq)

private def box27686_15_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1139_run32 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram1139_left : Option (Grid 12) := box27686_15_gram1139_leftRows.map Grid.ofRows
private theorem box27686_15_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1139_run32 0 0 3 7 (27468391284405) false = box27686_15_gram1139_left := by decide +kernel

private def box27686_15_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1139_run32 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram1139_right : Option (Grid 12) := box27686_15_gram1139_rightRows.map Grid.ofRows
private theorem box27686_15_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1139_run32 0 0 3 7 (27468391284405) true = box27686_15_gram1139_right := by decide +kernel

private def box27686_15_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1139_left.bind (run row27686Orientation.signs 32 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671a471a3716371537132a0a940914042a781a761a5a675b375b79497a387a375a352a371a390a3b783a2735273a173a073a653914376a26352a371537143717031))).map Grid.toRows)
private def box27686_15_gram1140_run0 : Option (Grid 12) := box27686_15_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1140_run0_eq : (box27686_15_gram1139_left.bind (run row27686Orientation.signs 32 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671a471a3716371537132a0a940914042a781a761a5a675b375b79497a387a375a352a371a390a3b783a2735273a173a073a653914376a26352a371537143717031)) = box27686_15_gram1140_run0 := by decide +kernel

private def box27686_15_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1140_run0.bind (run row27686Orientation.signs 32 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671))).map Grid.toRows)
private def box27686_15_gram1140_run32 : Option (Grid 12) := box27686_15_gram1140_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1140_run32_eq : (box27686_15_gram1140_run0.bind (run row27686Orientation.signs 32 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671)) = box27686_15_gram1140_run32 := by decide +kernel

private def box27686_15_gram1140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1140_run32.bind (run row27686Orientation.signs 2 0x605460a3))).map Grid.toRows)
private def box27686_15_gram1140_run64 : Option (Grid 12) := box27686_15_gram1140_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1140_run64_eq : (box27686_15_gram1140_run32.bind (run row27686Orientation.signs 2 0x605460a3)) = box27686_15_gram1140_run64 := by decide +kernel

private theorem box27686_15_gram1140_run : box27686_15_gram1139_left.bind (run row27686Orientation.signs 66 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671a471a3716371537132a0a940914042a781a761a5a675b375b79497a387a375a352a371a390a3b783a2735273a173a073a653914376a26352a371537143717031) = box27686_15_gram1140_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671a471a3716371537132a0a940914042a781a761a5a675b375b79497a387a375a352a371a390a3b783a2735273a173a073a653914376a26352a371537143717031 box27686_15_gram1140_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671 box27686_15_gram1140_run32_eq (box27686_15_gram1140_run64_eq))

def box27686_15_gram1140 : Tree 12 := .close 66 0x605460a350a36493a073a65364536492635264325471a371537143714231a03170315031403163b943a7b37596a375a392a352a371a321a3b783a2735273635287a19671a471a3716371537132a0a940914042a781a761a5a675b375b79497a387a375a352a371a390a3b783a2735273a173a073a653914376a26352a371537143717031
private theorem box27686_15_gram1140_checked : box27686_15_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1139_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1140_run (by decide +kernel)

private def box27686_15_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1139_right.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2a07287a1a4715471a37153714371a03170314031a62132a0a94043a781a761a5a675b375b79497a387a375a371a321a390a3b783a273a1732173a072a3717031))).map Grid.toRows)
private def box27686_15_gram1141_run0 : Option (Grid 12) := box27686_15_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1141_run0_eq : (box27686_15_gram1139_right.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2a07287a1a4715471a37153714371a03170314031a62132a0a94043a781a761a5a675b375b79497a387a375a371a321a390a3b783a273a1732173a072a3717031)) = box27686_15_gram1141_run0 := by decide +kernel

private def box27686_15_gram1141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1141_run0.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2))).map Grid.toRows)
private def box27686_15_gram1141_run32 : Option (Grid 12) := box27686_15_gram1141_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1141_run32_eq : (box27686_15_gram1141_run0.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2)) = box27686_15_gram1141_run32 := by decide +kernel

private def box27686_15_gram1141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1141_run32.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273))).map Grid.toRows)
private def box27686_15_gram1141_run64 : Option (Grid 12) := box27686_15_gram1141_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1141_run64_eq : (box27686_15_gram1141_run32.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273)) = box27686_15_gram1141_run64 := by decide +kernel

private def box27686_15_gram1141_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1141_run64.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b37563756175))).map Grid.toRows)
private def box27686_15_gram1141_run96 : Option (Grid 12) := box27686_15_gram1141_run96Rows.map Grid.ofRows
private theorem box27686_15_gram1141_run96_eq : (box27686_15_gram1141_run64.bind (run row27686Orientation.signs 32 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b37563756175)) = box27686_15_gram1141_run96 := by decide +kernel

private def box27686_15_gram1141_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1141_run96.bind (run row27686Orientation.signs 4 0x61a5a6959675a965))).map Grid.toRows)
private def box27686_15_gram1141_run128 : Option (Grid 12) := box27686_15_gram1141_run128Rows.map Grid.ofRows
private theorem box27686_15_gram1141_run128_eq : (box27686_15_gram1141_run96.bind (run row27686Orientation.signs 4 0x61a5a6959675a965)) = box27686_15_gram1141_run128 := by decide +kernel

private theorem box27686_15_gram1141_run : box27686_15_gram1139_right.bind (run row27686Orientation.signs 132 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2a07287a1a4715471a37153714371a03170314031a62132a0a94043a781a761a5a675b375b79497a387a375a371a321a390a3b783a273a1732173a072a3717031) = box27686_15_gram1141_run128 :=
  run_from_eq row27686Orientation.signs 32 100 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2a07287a1a4715471a37153714371a03170314031a62132a0a94043a781a761a5a675b375b79497a387a375a371a321a390a3b783a273a1732173a072a3717031 box27686_15_gram1141_run0_eq (run_from_eq row27686Orientation.signs 32 68 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2 box27686_15_gram1141_run32_eq (run_from_eq row27686Orientation.signs 32 36 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273 box27686_15_gram1141_run64_eq (run_from_eq row27686Orientation.signs 32 4 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b37563756175 box27686_15_gram1141_run96_eq (box27686_15_gram1141_run128_eq))))

def box27686_15_gram1141 : Tree 12 := .close 132 0x61a5a6959675a9659765619495749174975496a375a391a3a6936493a9539753a6536492a3829562763264715471826192a032a0a940954086b963b996b898b66475b3756375617575a392a321a390a3a2738273527381a2a0729562b7819671a3715371645197414231a03170318621762192a032a0a94098409140617597a321a390a3b193a273827321738073914381a2a13287a1847150314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a380a3b783a2738273a173217376a2a07287a1a4715471a37153714371a03170314031a62132a0a94043a781a761a5a675b375b79497a387a375a371a321a390a3b783a273a1732173a072a3717031
private theorem box27686_15_gram1141_checked : box27686_15_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1139_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1141_run (by decide +kernel)

def box27686_15_gram1139 : Tree 12 := .split 47 0xa653635232a0a273527332a0a27332a0a940a27332a0a27332a075a3a273a07287a1a37153714371a0317031403143a781a787a375a371a36372a471a37132a071a3a273a07287a1a371a031703132a071a3a273a173a072a37170313270 3 7 (27468391284405) box27686_15_gram1140 box27686_15_gram1141
private theorem box27686_15_gram1139_checked : box27686_15_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1139_run box27686_15_gram1139_left_eq box27686_15_gram1139_right_eq box27686_15_gram1140_checked box27686_15_gram1141_checked

private def box27686_15_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1138_right.bind (run row27686Orientation.signs 9 0x327070a2a03171a5a17575a3a273a3717031))).map Grid.toRows)
private def box27686_15_gram1142_run0 : Option (Grid 12) := box27686_15_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1142_run0_eq : (box27686_15_gram1138_right.bind (run row27686Orientation.signs 9 0x327070a2a03171a5a17575a3a273a3717031)) = box27686_15_gram1142_run0 := by decide +kernel

private theorem box27686_15_gram1142_run : box27686_15_gram1138_right.bind (run row27686Orientation.signs 9 0x327070a2a03171a5a17575a3a273a3717031) = box27686_15_gram1142_run0 :=
  box27686_15_gram1142_run0_eq

private def box27686_15_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1142_run0 0 0 1 7 (-46888776933555) false).map Grid.toRows)
private def box27686_15_gram1142_left : Option (Grid 12) := box27686_15_gram1142_leftRows.map Grid.ofRows
private theorem box27686_15_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1142_run0 0 0 1 7 (-46888776933555) false = box27686_15_gram1142_left := by decide +kernel

private def box27686_15_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1142_run0 0 0 1 7 (-46888776933555) true).map Grid.toRows)
private def box27686_15_gram1142_right : Option (Grid 12) := box27686_15_gram1142_rightRows.map Grid.ofRows
private theorem box27686_15_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1142_run0 0 0 1 7 (-46888776933555) true = box27686_15_gram1142_right := by decide +kernel

private def box27686_15_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1142_left.bind (run row27686Orientation.signs 7 0x32a0a27332a0a273a072a3717031))).map Grid.toRows)
private def box27686_15_gram1143_run0 : Option (Grid 12) := box27686_15_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1143_run0_eq : (box27686_15_gram1142_left.bind (run row27686Orientation.signs 7 0x32a0a27332a0a273a072a3717031)) = box27686_15_gram1143_run0 := by decide +kernel

private theorem box27686_15_gram1143_run : box27686_15_gram1142_left.bind (run row27686Orientation.signs 7 0x32a0a27332a0a273a072a3717031) = box27686_15_gram1143_run0 :=
  box27686_15_gram1143_run0_eq

private def box27686_15_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1143_run0 0 0 1 10 (174636993492979) false).map Grid.toRows)
private def box27686_15_gram1143_left : Option (Grid 12) := box27686_15_gram1143_leftRows.map Grid.ofRows
private theorem box27686_15_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1143_run0 0 0 1 10 (174636993492979) false = box27686_15_gram1143_left := by decide +kernel

private def box27686_15_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1143_run0 0 0 1 10 (174636993492979) true).map Grid.toRows)
private def box27686_15_gram1143_right : Option (Grid 12) := box27686_15_gram1143_rightRows.map Grid.ofRows
private theorem box27686_15_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1143_run0 0 0 1 10 (174636993492979) true = box27686_15_gram1143_right := by decide +kernel

private def box27686_15_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1143_left.bind (run row27686Orientation.signs 5 0x43a776a287a175a1a471))).map Grid.toRows)
private def box27686_15_gram1144_run0 : Option (Grid 12) := box27686_15_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1144_run0_eq : (box27686_15_gram1143_left.bind (run row27686Orientation.signs 5 0x43a776a287a175a1a471)) = box27686_15_gram1144_run0 := by decide +kernel

private theorem box27686_15_gram1144_run : box27686_15_gram1143_left.bind (run row27686Orientation.signs 5 0x43a776a287a175a1a471) = box27686_15_gram1144_run0 :=
  box27686_15_gram1144_run0_eq

private def box27686_15_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1144_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram1144_left : Option (Grid 12) := box27686_15_gram1144_leftRows.map Grid.ofRows
private theorem box27686_15_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1144_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1144_left := by decide +kernel

private def box27686_15_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1144_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram1144_right : Option (Grid 12) := box27686_15_gram1144_rightRows.map Grid.ofRows
private theorem box27686_15_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1144_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1144_right := by decide +kernel

private def box27686_15_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1144_left.bind (run row27686Orientation.signs 32 0x84a761a581a2a621a94061a590a38273a62132a0a94021a761a590a3a2732173a62132a0a94021a761a590a3a273217332a0a940a27332a0a27376a2a031403132a043a7a67587a375a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_15_gram1145_run0 : Option (Grid 12) := box27686_15_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1145_run0_eq : (box27686_15_gram1144_left.bind (run row27686Orientation.signs 32 0x84a761a581a2a621a94061a590a38273a62132a0a94021a761a590a3a2732173a62132a0a94021a761a590a3a273217332a0a940a27332a0a27376a2a031403132a043a7a67587a375a3a273a072a371537143717031)) = box27686_15_gram1145_run0 := by decide +kernel

private def box27686_15_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1145_run0.bind (run row27686Orientation.signs 11 0x84a761a581a2a621a94061a590a38273a62132a0a940))).map Grid.toRows)
private def box27686_15_gram1145_run32 : Option (Grid 12) := box27686_15_gram1145_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1145_run32_eq : (box27686_15_gram1145_run0.bind (run row27686Orientation.signs 11 0x84a761a581a2a621a94061a590a38273a62132a0a940)) = box27686_15_gram1145_run32 := by decide +kernel

private theorem box27686_15_gram1145_run : box27686_15_gram1144_left.bind (run row27686Orientation.signs 43 0x84a761a581a2a621a94061a590a38273a62132a0a94021a761a590a3a2732173a62132a0a94021a761a590a3a273217332a0a940a27332a0a27376a2a031403132a043a7a67587a375a3a273a072a371537143717031) = box27686_15_gram1145_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x84a761a581a2a621a94061a590a38273a62132a0a94021a761a590a3a2732173a62132a0a94021a761a590a3a273217332a0a940a27332a0a27376a2a031403132a043a7a67587a375a3a273a072a371537143717031 box27686_15_gram1145_run0_eq (box27686_15_gram1145_run32_eq)

private def box27686_15_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1145_run32 0 0 1 7 (-57420525575945) false).map Grid.toRows)
private def box27686_15_gram1145_left : Option (Grid 12) := box27686_15_gram1145_leftRows.map Grid.ofRows
private theorem box27686_15_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1145_run32 0 0 1 7 (-57420525575945) false = box27686_15_gram1145_left := by decide +kernel

private def box27686_15_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1145_run32 0 0 1 7 (-57420525575945) true).map Grid.toRows)
private def box27686_15_gram1145_right : Option (Grid 12) := box27686_15_gram1145_rightRows.map Grid.ofRows
private theorem box27686_15_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1145_run32 0 0 1 7 (-57420525575945) true = box27686_15_gram1145_right := by decide +kernel

private def box27686_15_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1145_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661758273217381a2967197318621762132a0984021a7617597a387a375a381a390a380a3a273217380739143a0728471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1146_run0 : Option (Grid 12) := box27686_15_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1146_run0_eq : (box27686_15_gram1145_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661758273217381a2967197318621762132a0984021a7617597a387a375a381a390a380a3a273217380739143a0728471a3715371437170317621)) = box27686_15_gram1146_run0 := by decide +kernel

private def box27686_15_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1146_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_15_gram1146_run32 : Option (Grid 12) := box27686_15_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1146_run32_eq : (box27686_15_gram1146_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_15_gram1146_run32 := by decide +kernel

private theorem box27686_15_gram1146_run : box27686_15_gram1145_left.bind (run row27686Orientation.signs 33 0x862186b996b898b661758273217381a2967197318621762132a0984021a7617597a387a375a381a390a380a3a273217380739143a0728471a3715371437170317621) = box27686_15_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862186b996b898b661758273217381a2967197318621762132a0984021a7617597a387a375a381a390a380a3a273217380739143a0728471a3715371437170317621 box27686_15_gram1146_run0_eq (box27686_15_gram1146_run32_eq)

def box27686_15_gram1146 : Tree 12 := .close 33 0x862186b996b898b661758273217381a2967197318621762132a0984021a7617597a387a375a381a390a380a3a273217380739143a0728471a3715371437170317621
private theorem box27686_15_gram1146_checked : box27686_15_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1145_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1146_run (by decide +kernel)

private def box27686_15_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1145_right.bind (run row27686Orientation.signs 32 0x9560954060a996b898b6957690a3507370a29671547153719731a03150314031a621862176216021a9409840914043a781a721a7617587a375a321a390a380a3a27380739143a07287a1a4718471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1147_run0 : Option (Grid 12) := box27686_15_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1147_run0_eq : (box27686_15_gram1145_right.bind (run row27686Orientation.signs 32 0x9560954060a996b898b6957690a3507370a29671547153719731a03150314031a621862176216021a9409840914043a781a721a7617587a375a321a390a380a3a27380739143a07287a1a4718471a3715371437170317621)) = box27686_15_gram1147_run0 := by decide +kernel

private def box27686_15_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1147_run0.bind (run row27686Orientation.signs 12 0x9560954060a996b898b6957690a3507370a2967154715371))).map Grid.toRows)
private def box27686_15_gram1147_run32 : Option (Grid 12) := box27686_15_gram1147_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1147_run32_eq : (box27686_15_gram1147_run0.bind (run row27686Orientation.signs 12 0x9560954060a996b898b6957690a3507370a2967154715371)) = box27686_15_gram1147_run32 := by decide +kernel

private theorem box27686_15_gram1147_run : box27686_15_gram1145_right.bind (run row27686Orientation.signs 44 0x9560954060a996b898b6957690a3507370a29671547153719731a03150314031a621862176216021a9409840914043a781a721a7617587a375a321a390a380a3a27380739143a07287a1a4718471a3715371437170317621) = box27686_15_gram1147_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9560954060a996b898b6957690a3507370a29671547153719731a03150314031a621862176216021a9409840914043a781a721a7617587a375a321a390a380a3a27380739143a07287a1a4718471a3715371437170317621 box27686_15_gram1147_run0_eq (box27686_15_gram1147_run32_eq)

def box27686_15_gram1147 : Tree 12 := .close 44 0x9560954060a996b898b6957690a3507370a29671547153719731a03150314031a621862176216021a9409840914043a781a721a7617587a375a321a390a380a3a27380739143a07287a1a4718471a3715371437170317621
private theorem box27686_15_gram1147_checked : box27686_15_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1147_run (by decide +kernel)

def box27686_15_gram1145 : Tree 12 := .split 43 0x84a761a581a2a621a94061a590a38273a62132a0a94021a761a590a3a2732173a62132a0a94021a761a590a3a273217332a0a940a27332a0a27376a2a031403132a043a7a67587a375a3a273a072a371537143717031 1 7 (-57420525575945) box27686_15_gram1146 box27686_15_gram1147
private theorem box27686_15_gram1145_checked : box27686_15_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1144_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1145_run box27686_15_gram1145_left_eq box27686_15_gram1145_right_eq box27686_15_gram1146_checked box27686_15_gram1147_checked

private def box27686_15_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1144_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a582732173a62161a5a62132a021a761a5a273217332a0a273a65376536352a031403132a043a787a3a27352736372a072a371537143717031))).map Grid.toRows)
private def box27686_15_gram1148_run0 : Option (Grid 12) := box27686_15_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1148_run0_eq : (box27686_15_gram1144_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a582732173a62161a5a62132a021a761a5a273217332a0a273a65376536352a031403132a043a787a3a27352736372a072a371537143717031)) = box27686_15_gram1148_run0 := by decide +kernel

private theorem box27686_15_gram1148_run : box27686_15_gram1144_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a582732173a62161a5a62132a021a761a5a273217332a0a273a65376536352a031403132a043a787a3a27352736372a072a371537143717031) = box27686_15_gram1148_run0 :=
  box27686_15_gram1148_run0_eq

private def box27686_15_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1148_run0 0 0 1 7 (-57420525575945) false).map Grid.toRows)
private def box27686_15_gram1148_left : Option (Grid 12) := box27686_15_gram1148_leftRows.map Grid.ofRows
private theorem box27686_15_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1148_run0 0 0 1 7 (-57420525575945) false = box27686_15_gram1148_left := by decide +kernel

private def box27686_15_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1148_run0 0 0 1 7 (-57420525575945) true).map Grid.toRows)
private def box27686_15_gram1148_right : Option (Grid 12) := box27686_15_gram1148_rightRows.map Grid.ofRows
private theorem box27686_15_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1148_run0 0 0 1 7 (-57420525575945) true = box27686_15_gram1148_right := by decide +kernel

private def box27686_15_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1148_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731503140318621762132a0a940984091402130321084a743a732a721a7617587a381a380a3a2732173a073807350739143a07275a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram1149_run0 : Option (Grid 12) := box27686_15_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1149_run0_eq : (box27686_15_gram1148_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731503140318621762132a0a940984091402130321084a743a732a721a7617587a381a380a3a2732173a073807350739143a07275a1a471a3715371437170317621)) = box27686_15_gram1149_run0 := by decide +kernel

private def box27686_15_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1149_run0.bind (run row27686Orientation.signs 27 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731))).map Grid.toRows)
private def box27686_15_gram1149_run32 : Option (Grid 12) := box27686_15_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1149_run32_eq : (box27686_15_gram1149_run0.bind (run row27686Orientation.signs 27 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731)) = box27686_15_gram1149_run32 := by decide +kernel

private theorem box27686_15_gram1149_run : box27686_15_gram1148_left.bind (run row27686Orientation.signs 59 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731503140318621762132a0a940984091402130321084a743a732a721a7617587a381a380a3a2732173a073807350739143a07275a1a471a3715371437170317621) = box27686_15_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731503140318621762132a0a940984091402130321084a743a732a721a7617587a381a380a3a2732173a073807350739143a07275a1a471a3715371437170317621 box27686_15_gram1149_run0_eq (box27686_15_gram1149_run32_eq)

def box27686_15_gram1149 : Tree 12 := .close 59 0x98b69671862176219840974091402130321086b996b821a798b6617597a390a380a3a273827381a270a280a196718471a05197419731503140318621762132a0a940984091402130321084a743a732a721a7617587a381a380a3a2732173a073807350739143a07275a1a471a3715371437170317621
private theorem box27686_15_gram1149_checked : box27686_15_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1148_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1149_run (by decide +kernel)

private def box27686_15_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1148_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_15_gram1150_run0 : Option (Grid 12) := box27686_15_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1150_run0_eq : (box27686_15_gram1148_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_15_gram1150_run0 := by decide +kernel

private theorem box27686_15_gram1150_run : box27686_15_gram1148_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_15_gram1150_run0 :=
  box27686_15_gram1150_run0_eq

def box27686_15_gram1150 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_15_gram1150_checked : box27686_15_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1148_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1150_run (by decide +kernel)

def box27686_15_gram1148 : Tree 12 := .split 32 0x61a5a651a62161a582732173a62161a5a62132a021a761a5a273217332a0a273a65376536352a031403132a043a787a3a27352736372a072a371537143717031 1 7 (-57420525575945) box27686_15_gram1149 box27686_15_gram1150
private theorem box27686_15_gram1148_checked : box27686_15_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1144_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1148_run box27686_15_gram1148_left_eq box27686_15_gram1148_right_eq box27686_15_gram1149_checked box27686_15_gram1150_checked

def box27686_15_gram1144 : Tree 12 := .split 5 0x43a776a287a175a1a471 3 7 (51371721832347) box27686_15_gram1145 box27686_15_gram1148
private theorem box27686_15_gram1144_checked : box27686_15_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1143_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1144_run box27686_15_gram1144_left_eq box27686_15_gram1144_right_eq box27686_15_gram1145_checked box27686_15_gram1148_checked

private def box27686_15_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1143_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_15_gram1151_run0 : Option (Grid 12) := box27686_15_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1151_run0_eq : (box27686_15_gram1143_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_15_gram1151_run0 := by decide +kernel

private theorem box27686_15_gram1151_run : box27686_15_gram1143_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_15_gram1151_run0 :=
  box27686_15_gram1151_run0_eq

def box27686_15_gram1151 : Tree 12 := .close 1 0xa531
private theorem box27686_15_gram1151_checked : box27686_15_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1143_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1151_run (by decide +kernel)

def box27686_15_gram1143 : Tree 12 := .split 7 0x32a0a27332a0a273a072a3717031 1 10 (174636993492979) box27686_15_gram1144 box27686_15_gram1151
private theorem box27686_15_gram1143_checked : box27686_15_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1142_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1143_run box27686_15_gram1143_left_eq box27686_15_gram1143_right_eq box27686_15_gram1144_checked box27686_15_gram1151_checked

private def box27686_15_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1142_right.bind (run row27686Orientation.signs 15 0x21a3a37273a1a321321021a7a17521a3a27332a0a273a07273a1a3717031))).map Grid.toRows)
private def box27686_15_gram1152_run0 : Option (Grid 12) := box27686_15_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1152_run0_eq : (box27686_15_gram1142_right.bind (run row27686Orientation.signs 15 0x21a3a37273a1a321321021a7a17521a3a27332a0a273a07273a1a3717031)) = box27686_15_gram1152_run0 := by decide +kernel

private theorem box27686_15_gram1152_run : box27686_15_gram1142_right.bind (run row27686Orientation.signs 15 0x21a3a37273a1a321321021a7a17521a3a27332a0a273a07273a1a3717031) = box27686_15_gram1152_run0 :=
  box27686_15_gram1152_run0_eq

def box27686_15_gram1152 : Tree 12 := .close 15 0x21a3a37273a1a321321021a7a17521a3a27332a0a273a07273a1a3717031
private theorem box27686_15_gram1152_checked : box27686_15_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1152_run (by decide +kernel)

def box27686_15_gram1142 : Tree 12 := .split 9 0x327070a2a03171a5a17575a3a273a3717031 1 7 (-46888776933555) box27686_15_gram1143 box27686_15_gram1152
private theorem box27686_15_gram1142_checked : box27686_15_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1142_run box27686_15_gram1142_left_eq box27686_15_gram1142_right_eq box27686_15_gram1143_checked box27686_15_gram1152_checked

def box27686_15_gram1138 : Tree 12 := .split 4 0x92307032a0317031 3 7 (39420056558376) box27686_15_gram1139 box27686_15_gram1142
theorem box27686_15_gram1138_checked : box27686_15_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1030_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1138_run box27686_15_gram1138_left_eq box27686_15_gram1138_right_eq box27686_15_gram1139_checked box27686_15_gram1142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
