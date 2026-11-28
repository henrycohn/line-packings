module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram123_left.bind (run row27679Orientation.signs 10 0xa387819398439143904380437541734154314031))).map Grid.toRows)
private def box27679_15_gram124_run0 : Option (Grid 12) := box27679_15_gram124_run0Rows.map Grid.ofRows
private theorem box27679_15_gram124_run0_eq : (box27679_15_gram123_left.bind (run row27679Orientation.signs 10 0xa387819398439143904380437541734154314031)) = box27679_15_gram124_run0 := by decide +kernel

private theorem box27679_15_gram124_run : box27679_15_gram123_left.bind (run row27679Orientation.signs 10 0xa387819398439143904380437541734154314031) = box27679_15_gram124_run0 :=
  box27679_15_gram124_run0_eq

private def box27679_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram124_run0 0 0 1 7 (-99924220506223) false).map Grid.toRows)
private def box27679_15_gram124_left : Option (Grid 12) := box27679_15_gram124_leftRows.map Grid.ofRows
private theorem box27679_15_gram124_left_eq : splitChild? row27679Orientation.signs box27679_15_gram124_run0 0 0 1 7 (-99924220506223) false = box27679_15_gram124_left := by decide +kernel

private def box27679_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram124_run0 0 0 1 7 (-99924220506223) true).map Grid.toRows)
private def box27679_15_gram124_right : Option (Grid 12) := box27679_15_gram124_rightRows.map Grid.ofRows
private theorem box27679_15_gram124_right_eq : splitChild? row27679Orientation.signs box27679_15_gram124_run0 0 0 1 7 (-99924220506223) true = box27679_15_gram124_right := by decide +kernel

private def box27679_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram124_left.bind (run row27679Orientation.signs 32 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084a073a9b0b490a095b08475a35041a9b0b490a387a895a095b084a0735043957185715471b490b08475a398718471a397a387a973817380739741754173417041))).map Grid.toRows)
private def box27679_15_gram125_run0 : Option (Grid 12) := box27679_15_gram125_run0Rows.map Grid.ofRows
private theorem box27679_15_gram125_run0_eq : (box27679_15_gram124_left.bind (run row27679Orientation.signs 32 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084a073a9b0b490a095b08475a35041a9b0b490a387a895a095b084a0735043957185715471b490b08475a398718471a397a387a973817380739741754173417041)) = box27679_15_gram125_run0 := by decide +kernel

private def box27679_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram125_run0.bind (run row27679Orientation.signs 19 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084))).map Grid.toRows)
private def box27679_15_gram125_run32 : Option (Grid 12) := box27679_15_gram125_run32Rows.map Grid.ofRows
private theorem box27679_15_gram125_run32_eq : (box27679_15_gram125_run0.bind (run row27679Orientation.signs 19 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084)) = box27679_15_gram125_run32 := by decide +kernel

private theorem box27679_15_gram125_run : box27679_15_gram124_left.bind (run row27679Orientation.signs 51 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084a073a9b0b490a095b08475a35041a9b0b490a387a895a095b084a0735043957185715471b490b08475a398718471a397a387a973817380739741754173417041) = box27679_15_gram125_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084a073a9b0b490a095b08475a35041a9b0b490a387a895a095b084a0735043957185715471b490b08475a398718471a397a387a973817380739741754173417041 box27679_15_gram125_run0_eq (box27679_15_gram125_run32_eq)

private def box27679_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram125_run32 0 0 3 4 (147394102926642) false).map Grid.toRows)
private def box27679_15_gram125_left : Option (Grid 12) := box27679_15_gram125_leftRows.map Grid.ofRows
private theorem box27679_15_gram125_left_eq : splitChild? row27679Orientation.signs box27679_15_gram125_run32 0 0 3 4 (147394102926642) false = box27679_15_gram125_left := by decide +kernel

private def box27679_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram125_run32 0 0 3 4 (147394102926642) true).map Grid.toRows)
private def box27679_15_gram125_right : Option (Grid 12) := box27679_15_gram125_rightRows.map Grid.ofRows
private theorem box27679_15_gram125_right_eq : splitChild? row27679Orientation.signs box27679_15_gram125_run32 0 0 3 4 (147394102926642) true = box27679_15_gram125_right := by decide +kernel

private def box27679_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram125_left.bind (run row27679Orientation.signs 32 0x85baa8b9b5a9b5848573a971a87154715371a9b0a197a097a095a175b08475a99873957184719741a9b0b490a095b08481938173a07380739843914390438043957175417341704154314031a9b0))).map Grid.toRows)
private def box27679_15_gram126_run0 : Option (Grid 12) := box27679_15_gram126_run0Rows.map Grid.ofRows
private theorem box27679_15_gram126_run0_eq : (box27679_15_gram125_left.bind (run row27679Orientation.signs 32 0x85baa8b9b5a9b5848573a971a87154715371a9b0a197a097a095a175b08475a99873957184719741a9b0b490a095b08481938173a07380739843914390438043957175417341704154314031a9b0)) = box27679_15_gram126_run0 := by decide +kernel

private def box27679_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram126_run0.bind (run row27679Orientation.signs 7 0x85baa8b9b5a9b5848573a971a871))).map Grid.toRows)
private def box27679_15_gram126_run32 : Option (Grid 12) := box27679_15_gram126_run32Rows.map Grid.ofRows
private theorem box27679_15_gram126_run32_eq : (box27679_15_gram126_run0.bind (run row27679Orientation.signs 7 0x85baa8b9b5a9b5848573a971a871)) = box27679_15_gram126_run32 := by decide +kernel

private theorem box27679_15_gram126_run : box27679_15_gram125_left.bind (run row27679Orientation.signs 39 0x85baa8b9b5a9b5848573a971a87154715371a9b0a197a097a095a175b08475a99873957184719741a9b0b490a095b08481938173a07380739843914390438043957175417341704154314031a9b0) = box27679_15_gram126_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x85baa8b9b5a9b5848573a971a87154715371a9b0a197a097a095a175b08475a99873957184719741a9b0b490a095b08481938173a07380739843914390438043957175417341704154314031a9b0 box27679_15_gram126_run0_eq (box27679_15_gram126_run32_eq)

def box27679_15_gram126 : Tree 12 := .close 39 0x85baa8b9b5a9b5848573a971a87154715371a9b0a197a097a095a175b08475a99873957184719741a9b0b490a095b08481938173a07380739843914390438043957175417341704154314031a9b0
private theorem box27679_15_gram126_checked : box27679_15_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram126_run (by decide +kernel)

private def box27679_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram125_right.bind (run row27679Orientation.signs 32 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b084819398738273b6439571847182719741a9b0b490327075a9b398a097a095b384b0848493819398738173807364539843914390438043957132717341534170414031a9b0))).map Grid.toRows)
private def box27679_15_gram127_run0 : Option (Grid 12) := box27679_15_gram127_run0Rows.map Grid.ofRows
private theorem box27679_15_gram127_run0_eq : (box27679_15_gram125_right.bind (run row27679Orientation.signs 32 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b084819398738273b6439571847182719741a9b0b490327075a9b398a097a095b384b0848493819398738173807364539843914390438043957132717341534170414031a9b0)) = box27679_15_gram127_run0 := by decide +kernel

private def box27679_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram127_run0.bind (run row27679Orientation.signs 32 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b08481939873))).map Grid.toRows)
private def box27679_15_gram127_run32 : Option (Grid 12) := box27679_15_gram127_run32Rows.map Grid.ofRows
private theorem box27679_15_gram127_run32_eq : (box27679_15_gram127_run0.bind (run row27679Orientation.signs 32 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b08481939873)) = box27679_15_gram127_run32 := by decide +kernel

private def box27679_15_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram127_run32.bind (run row27679Orientation.signs 32 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a871))).map Grid.toRows)
private def box27679_15_gram127_run64 : Option (Grid 12) := box27679_15_gram127_run64Rows.map Grid.ofRows
private theorem box27679_15_gram127_run64_eq : (box27679_15_gram127_run32.bind (run row27679Orientation.signs 32 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a871)) = box27679_15_gram127_run64 := by decide +kernel

private def box27679_15_gram127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram127_run64.bind (run row27679Orientation.signs 6 0x65a2a65252a9a28792a65296))).map Grid.toRows)
private def box27679_15_gram127_run96 : Option (Grid 12) := box27679_15_gram127_run96Rows.map Grid.ofRows
private theorem box27679_15_gram127_run96_eq : (box27679_15_gram127_run64.bind (run row27679Orientation.signs 6 0x65a2a65252a9a28792a65296)) = box27679_15_gram127_run96 := by decide +kernel

private theorem box27679_15_gram127_run : box27679_15_gram125_right.bind (run row27679Orientation.signs 102 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b084819398738273b6439571847182719741a9b0b490327075a9b398a097a095b384b0848493819398738173807364539843914390438043957132717341534170414031a9b0) = box27679_15_gram127_run96 :=
  run_from_eq row27679Orientation.signs 32 70 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b084819398738273b6439571847182719741a9b0b490327075a9b398a097a095b384b0848493819398738173807364539843914390438043957132717341534170414031a9b0 box27679_15_gram127_run0_eq (run_from_eq row27679Orientation.signs 32 38 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b08481939873 box27679_15_gram127_run32_eq (run_from_eq row27679Orientation.signs 32 6 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a871 box27679_15_gram127_run64_eq (box27679_15_gram127_run96_eq)))

def box27679_15_gram127 : Tree 12 := .close 102 0x65a2a65252a9a28792a65296a695a67382737632a9719571a9b092a03270a8b975a9a397a197a097a287a375a175b084a971a05170515031a9b0a8b975a984a7a197a097a175b084a971a8719571a4715371a051a9b0b490a49075a9a197a097a095a175b0849571a9b0b49075a9a097a095b08495718471a9b0b49063b975a9b398a097a095b084819398738273b6439571847182719741a9b0b490327075a9b398a097a095b384b0848493819398738173807364539843914390438043957132717341534170414031a9b0
private theorem box27679_15_gram127_checked : box27679_15_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram127_run (by decide +kernel)

def box27679_15_gram125 : Tree 12 := .split 51 0x75a9a095a07395715471a9b075a9a395a095a0739571a9b075a9a395a0959571a9b0a095b084a073a9b0b490a095b08475a35041a9b0b490a387a895a095b084a0735043957185715471b490b08475a398718471a397a387a973817380739741754173417041 3 4 (147394102926642) box27679_15_gram126 box27679_15_gram127
private theorem box27679_15_gram125_checked : box27679_15_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram125_run box27679_15_gram125_left_eq box27679_15_gram125_right_eq box27679_15_gram126_checked box27679_15_gram127_checked

private def box27679_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram124_right.bind (run row27679Orientation.signs 6 0x9871a397a973817397417341))).map Grid.toRows)
private def box27679_15_gram128_run0 : Option (Grid 12) := box27679_15_gram128_run0Rows.map Grid.ofRows
private theorem box27679_15_gram128_run0_eq : (box27679_15_gram124_right.bind (run row27679Orientation.signs 6 0x9871a397a973817397417341)) = box27679_15_gram128_run0 := by decide +kernel

private theorem box27679_15_gram128_run : box27679_15_gram124_right.bind (run row27679Orientation.signs 6 0x9871a397a973817397417341) = box27679_15_gram128_run0 :=
  box27679_15_gram128_run0_eq

private def box27679_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram128_run0 0 0 3 4 (147394102926642) false).map Grid.toRows)
private def box27679_15_gram128_left : Option (Grid 12) := box27679_15_gram128_leftRows.map Grid.ofRows
private theorem box27679_15_gram128_left_eq : splitChild? row27679Orientation.signs box27679_15_gram128_run0 0 0 3 4 (147394102926642) false = box27679_15_gram128_left := by decide +kernel

private def box27679_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram128_run0 0 0 3 4 (147394102926642) true).map Grid.toRows)
private def box27679_15_gram128_right : Option (Grid 12) := box27679_15_gram128_rightRows.map Grid.ofRows
private theorem box27679_15_gram128_right_eq : splitChild? row27679Orientation.signs box27679_15_gram128_run0 0 0 3 4 (147394102926642) true = box27679_15_gram128_right := by decide +kernel

private def box27679_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram128_left.bind (run row27679Orientation.signs 32 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b08450439571847154718621b49086b9b08475a3b1938193987382732173a07384718271974153413270619780739843914390438043547175417341704154314031))).map Grid.toRows)
private def box27679_15_gram129_run0 : Option (Grid 12) := box27679_15_gram129_run0Rows.map Grid.ofRows
private theorem box27679_15_gram129_run0_eq : (box27679_15_gram128_left.bind (run row27679Orientation.signs 32 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b08450439571847154718621b49086b9b08475a3b1938193987382732173a07384718271974153413270619780739843914390438043547175417341704154314031)) = box27679_15_gram129_run0 := by decide +kernel

private def box27679_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram129_run0.bind (run row27679Orientation.signs 25 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b084))).map Grid.toRows)
private def box27679_15_gram129_run32 : Option (Grid 12) := box27679_15_gram129_run32Rows.map Grid.ofRows
private theorem box27679_15_gram129_run32_eq : (box27679_15_gram129_run0.bind (run row27679Orientation.signs 25 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b084)) = box27679_15_gram129_run32 := by decide +kernel

private theorem box27679_15_gram129_run : box27679_15_gram128_left.bind (run row27679Orientation.signs 57 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b08450439571847154718621b49086b9b08475a3b1938193987382732173a07384718271974153413270619780739843914390438043547175417341704154314031) = box27679_15_gram129_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b08450439571847154718621b49086b9b08475a3b1938193987382732173a07384718271974153413270619780739843914390438043547175417341704154314031 box27679_15_gram129_run0_eq (box27679_15_gram129_run32_eq)

private def box27679_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram129_run32 0 0 1 7 (-97863989666440) false).map Grid.toRows)
private def box27679_15_gram129_left : Option (Grid 12) := box27679_15_gram129_leftRows.map Grid.ofRows
private theorem box27679_15_gram129_left_eq : splitChild? row27679Orientation.signs box27679_15_gram129_run32 0 0 1 7 (-97863989666440) false = box27679_15_gram129_left := by decide +kernel

private def box27679_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram129_run32 0 0 1 7 (-97863989666440) true).map Grid.toRows)
private def box27679_15_gram129_right : Option (Grid 12) := box27679_15_gram129_rightRows.map Grid.ofRows
private theorem box27679_15_gram129_right_eq : splitChild? row27679Orientation.signs box27679_15_gram129_run32 0 0 1 7 (-97863989666440) true = box27679_15_gram129_right := by decide +kernel

private def box27679_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram129_left.bind (run row27679Orientation.signs 24 0xb0a9a097a965a673763295717031a9b0327063b9b398a397a375b08498738073b6818471537132719741754173417031))).map Grid.toRows)
private def box27679_15_gram130_run0 : Option (Grid 12) := box27679_15_gram130_run0Rows.map Grid.ofRows
private theorem box27679_15_gram130_run0_eq : (box27679_15_gram129_left.bind (run row27679Orientation.signs 24 0xb0a9a097a965a673763295717031a9b0327063b9b398a397a375b08498738073b6818471537132719741754173417031)) = box27679_15_gram130_run0 := by decide +kernel

private theorem box27679_15_gram130_run : box27679_15_gram129_left.bind (run row27679Orientation.signs 24 0xb0a9a097a965a673763295717031a9b0327063b9b398a397a375b08498738073b6818471537132719741754173417031) = box27679_15_gram130_run0 :=
  box27679_15_gram130_run0_eq

def box27679_15_gram130 : Tree 12 := .close 24 0xb0a9a097a965a673763295717031a9b0327063b9b398a397a375b08498738073b6818471537132719741754173417031
private theorem box27679_15_gram130_checked : box27679_15_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram130_run (by decide +kernel)

private def box27679_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram129_right.bind (run row27679Orientation.signs 32 0x50b9b5a9b0a9a965a065b584b0846083a673867385738073607276329571847170315031a9b0b490327086b963b975a9b3987695a095a375b084987381738073b68195718471547153713271974173417031))).map Grid.toRows)
private def box27679_15_gram131_run0 : Option (Grid 12) := box27679_15_gram131_run0Rows.map Grid.ofRows
private theorem box27679_15_gram131_run0_eq : (box27679_15_gram129_right.bind (run row27679Orientation.signs 32 0x50b9b5a9b0a9a965a065b584b0846083a673867385738073607276329571847170315031a9b0b490327086b963b975a9b3987695a095a375b084987381738073b68195718471547153713271974173417031)) = box27679_15_gram131_run0 := by decide +kernel

private def box27679_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram131_run0.bind (run row27679Orientation.signs 9 0x50b9b5a9b0a9a965a065b584b0846083a673))).map Grid.toRows)
private def box27679_15_gram131_run32 : Option (Grid 12) := box27679_15_gram131_run32Rows.map Grid.ofRows
private theorem box27679_15_gram131_run32_eq : (box27679_15_gram131_run0.bind (run row27679Orientation.signs 9 0x50b9b5a9b0a9a965a065b584b0846083a673)) = box27679_15_gram131_run32 := by decide +kernel

private theorem box27679_15_gram131_run : box27679_15_gram129_right.bind (run row27679Orientation.signs 41 0x50b9b5a9b0a9a965a065b584b0846083a673867385738073607276329571847170315031a9b0b490327086b963b975a9b3987695a095a375b084987381738073b68195718471547153713271974173417031) = box27679_15_gram131_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x50b9b5a9b0a9a965a065b584b0846083a673867385738073607276329571847170315031a9b0b490327086b963b975a9b3987695a095a375b084987381738073b68195718471547153713271974173417031 box27679_15_gram131_run0_eq (box27679_15_gram131_run32_eq)

def box27679_15_gram131 : Tree 12 := .close 41 0x50b9b5a9b0a9a965a065b584b0846083a673867385738073607276329571847170315031a9b0b490327086b963b975a9b3987695a095a375b084987381738073b68195718471547153713271974173417031
private theorem box27679_15_gram131_checked : box27679_15_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram131_run (by decide +kernel)

def box27679_15_gram129 : Tree 12 := .split 57 0x75a99571a9b075a9a397a097a0959571a9b075a9a097a0959571a9b075a9a097a9b0a097a095b084a9b0b490a095b184b08450439571847154718621b49086b9b08475a3b1938193987382732173a07384718271974153413270619780739843914390438043547175417341704154314031 1 7 (-97863989666440) box27679_15_gram130 box27679_15_gram131
private theorem box27679_15_gram129_checked : box27679_15_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram129_run box27679_15_gram129_left_eq box27679_15_gram129_right_eq box27679_15_gram130_checked box27679_15_gram131_checked

private def box27679_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram128_right.bind (run row27679Orientation.signs 32 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490a095b084b19350439571847154715341b49086b9b3986197a097b08475a381939873827321738471547182719741327080739843914390438043734170414031))).map Grid.toRows)
private def box27679_15_gram132_run0 : Option (Grid 12) := box27679_15_gram132_run0Rows.map Grid.ofRows
private theorem box27679_15_gram132_run0_eq : (box27679_15_gram128_right.bind (run row27679Orientation.signs 32 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490a095b084b19350439571847154715341b49086b9b3986197a097b08475a381939873827321738471547182719741327080739843914390438043734170414031)) = box27679_15_gram132_run0 := by decide +kernel

private def box27679_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram132_run0.bind (run row27679Orientation.signs 24 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490))).map Grid.toRows)
private def box27679_15_gram132_run32 : Option (Grid 12) := box27679_15_gram132_run32Rows.map Grid.ofRows
private theorem box27679_15_gram132_run32_eq : (box27679_15_gram132_run0.bind (run row27679Orientation.signs 24 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490)) = box27679_15_gram132_run32 := by decide +kernel

private theorem box27679_15_gram132_run : box27679_15_gram128_right.bind (run row27679Orientation.signs 56 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490a095b084b19350439571847154715341b49086b9b3986197a097b08475a381939873827321738471547182719741327080739843914390438043734170414031) = box27679_15_gram132_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490a095b084b19350439571847154715341b49086b9b3986197a097b08475a381939873827321738471547182719741327080739843914390438043734170414031 box27679_15_gram132_run0_eq (box27679_15_gram132_run32_eq)

private def box27679_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram132_run32 0 0 1 7 (-97863989666440) false).map Grid.toRows)
private def box27679_15_gram132_left : Option (Grid 12) := box27679_15_gram132_leftRows.map Grid.ofRows
private theorem box27679_15_gram132_left_eq : splitChild? row27679Orientation.signs box27679_15_gram132_run32 0 0 1 7 (-97863989666440) false = box27679_15_gram132_left := by decide +kernel

private def box27679_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram132_run32 0 0 1 7 (-97863989666440) true).map Grid.toRows)
private def box27679_15_gram132_right : Option (Grid 12) := box27679_15_gram132_rightRows.map Grid.ofRows
private theorem box27679_15_gram132_right_eq : splitChild? row27679Orientation.signs box27679_15_gram132_run32 0 0 1 7 (-97863989666440) true = box27679_15_gram132_right := by decide +kernel

private def box27679_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram132_left.bind (run row27679Orientation.signs 32 0x85baa8b9b5a995a77596a895a965a6738573b543763295718571a9b0327063b975a9b398a397a097a095a375b08498738073b681957184715471537132719741754173417031))).map Grid.toRows)
private def box27679_15_gram133_run0 : Option (Grid 12) := box27679_15_gram133_run0Rows.map Grid.ofRows
private theorem box27679_15_gram133_run0_eq : (box27679_15_gram132_left.bind (run row27679Orientation.signs 32 0x85baa8b9b5a995a77596a895a965a6738573b543763295718571a9b0327063b975a9b398a397a097a095a375b08498738073b681957184715471537132719741754173417031)) = box27679_15_gram133_run0 := by decide +kernel

private def box27679_15_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram133_run0.bind (run row27679Orientation.signs 3 0x85baa8b9b5a9))).map Grid.toRows)
private def box27679_15_gram133_run32 : Option (Grid 12) := box27679_15_gram133_run32Rows.map Grid.ofRows
private theorem box27679_15_gram133_run32_eq : (box27679_15_gram133_run0.bind (run row27679Orientation.signs 3 0x85baa8b9b5a9)) = box27679_15_gram133_run32 := by decide +kernel

private theorem box27679_15_gram133_run : box27679_15_gram132_left.bind (run row27679Orientation.signs 35 0x85baa8b9b5a995a77596a895a965a6738573b543763295718571a9b0327063b975a9b398a397a097a095a375b08498738073b681957184715471537132719741754173417031) = box27679_15_gram133_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x85baa8b9b5a995a77596a895a965a6738573b543763295718571a9b0327063b975a9b398a397a097a095a375b08498738073b681957184715471537132719741754173417031 box27679_15_gram133_run0_eq (box27679_15_gram133_run32_eq)

def box27679_15_gram133 : Tree 12 := .close 35 0x85baa8b9b5a995a77596a895a965a6738573b543763295718571a9b0327063b975a9b398a397a097a095a375b08498738073b681957184715471537132719741754173417031
private theorem box27679_15_gram133_checked : box27679_15_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram132_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram133_run (by decide +kernel)

private def box27679_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram132_right.bind (run row27679Orientation.signs 32 0x85baa8b9b5a995a77596a895a965a67385737563b5437632957185715371a9b0327063b975a9b398a397a395b08498738073b6819571847154713271974173417031))).map Grid.toRows)
private def box27679_15_gram134_run0 : Option (Grid 12) := box27679_15_gram134_run0Rows.map Grid.ofRows
private theorem box27679_15_gram134_run0_eq : (box27679_15_gram132_right.bind (run row27679Orientation.signs 32 0x85baa8b9b5a995a77596a895a965a67385737563b5437632957185715371a9b0327063b975a9b398a397a395b08498738073b6819571847154713271974173417031)) = box27679_15_gram134_run0 := by decide +kernel

private def box27679_15_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram134_run0.bind (run row27679Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box27679_15_gram134_run32 : Option (Grid 12) := box27679_15_gram134_run32Rows.map Grid.ofRows
private theorem box27679_15_gram134_run32_eq : (box27679_15_gram134_run0.bind (run row27679Orientation.signs 1 0x85ba)) = box27679_15_gram134_run32 := by decide +kernel

private theorem box27679_15_gram134_run : box27679_15_gram132_right.bind (run row27679Orientation.signs 33 0x85baa8b9b5a995a77596a895a965a67385737563b5437632957185715371a9b0327063b975a9b398a397a395b08498738073b6819571847154713271974173417031) = box27679_15_gram134_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x85baa8b9b5a995a77596a895a965a67385737563b5437632957185715371a9b0327063b975a9b398a397a395b08498738073b6819571847154713271974173417031 box27679_15_gram134_run0_eq (box27679_15_gram134_run32_eq)

def box27679_15_gram134 : Tree 12 := .close 33 0x85baa8b9b5a995a77596a895a965a67385737563b5437632957185715371a9b0327063b975a9b398a397a395b08498738073b6819571847154713271974173417031
private theorem box27679_15_gram134_checked : box27679_15_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram132_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram134_run (by decide +kernel)

def box27679_15_gram132 : Tree 12 := .split 56 0x75a99571a9b075a9a097a0959571a9b075a9a097a395a0959571a9b075a9a097a095a9b0b490a097b0848621a9b0b490a095b084b19350439571847154715341b49086b9b3986197a097b08475a381939873827321738471547182719741327080739843914390438043734170414031 1 7 (-97863989666440) box27679_15_gram133 box27679_15_gram134
private theorem box27679_15_gram132_checked : box27679_15_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram132_run box27679_15_gram132_left_eq box27679_15_gram132_right_eq box27679_15_gram133_checked box27679_15_gram134_checked

def box27679_15_gram128 : Tree 12 := .split 6 0x9871a397a973817397417341 3 4 (147394102926642) box27679_15_gram129 box27679_15_gram132
private theorem box27679_15_gram128_checked : box27679_15_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram128_run box27679_15_gram128_left_eq box27679_15_gram128_right_eq box27679_15_gram129_checked box27679_15_gram132_checked

def box27679_15_gram124 : Tree 12 := .split 10 0xa387819398439143904380437541734154314031 1 7 (-99924220506223) box27679_15_gram125 box27679_15_gram128
theorem box27679_15_gram124_checked : box27679_15_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram124_run box27679_15_gram124_left_eq box27679_15_gram124_right_eq box27679_15_gram125_checked box27679_15_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
