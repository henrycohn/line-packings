module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471))).map Grid.toRows)
private def box27919_5_gram103_run0 : Option (Grid 12) := box27919_5_gram103_run0Rows.map Grid.ofRows
private theorem box27919_5_gram103_run0_eq : (box27919_5_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471)) = box27919_5_gram103_run0 := by decide +kernel

private theorem box27919_5_gram103_run : box27919_5_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471) = box27919_5_gram103_run0 :=
  box27919_5_gram103_run0_eq

private def box27919_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram103_run0 0 0 3 7 (65738790323292) false).map Grid.toRows)
private def box27919_5_gram103_left : Option (Grid 12) := box27919_5_gram103_leftRows.map Grid.ofRows
private theorem box27919_5_gram103_left_eq : splitChild? row27919Orientation.signs box27919_5_gram103_run0 0 0 3 7 (65738790323292) false = box27919_5_gram103_left := by decide +kernel

private def box27919_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram103_run0 0 0 3 7 (65738790323292) true).map Grid.toRows)
private def box27919_5_gram103_right : Option (Grid 12) := box27919_5_gram103_rightRows.map Grid.ofRows
private theorem box27919_5_gram103_right_eq : splitChild? row27919Orientation.signs box27919_5_gram103_run0 0 0 3 7 (65738790323292) true = box27919_5_gram103_right := by decide +kernel

private def box27919_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram103_left.bind (run row27919Orientation.signs 32 0x3250527394503250527390535341504140313250715452735471437132507154547153415041403171545471715454714371715454717154547197b8b785437571549853b7818571547150717031))).map Grid.toRows)
private def box27919_5_gram104_run0 : Option (Grid 12) := box27919_5_gram104_run0Rows.map Grid.ofRows
private theorem box27919_5_gram104_run0_eq : (box27919_5_gram103_left.bind (run row27919Orientation.signs 32 0x3250527394503250527390535341504140313250715452735471437132507154547153415041403171545471715454714371715454717154547197b8b785437571549853b7818571547150717031)) = box27919_5_gram104_run0 := by decide +kernel

private def box27919_5_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram104_run0.bind (run row27919Orientation.signs 7 0x3250527394503250527390535341))).map Grid.toRows)
private def box27919_5_gram104_run32 : Option (Grid 12) := box27919_5_gram104_run32Rows.map Grid.ofRows
private theorem box27919_5_gram104_run32_eq : (box27919_5_gram104_run0.bind (run row27919Orientation.signs 7 0x3250527394503250527390535341)) = box27919_5_gram104_run32 := by decide +kernel

private theorem box27919_5_gram104_run : box27919_5_gram103_left.bind (run row27919Orientation.signs 39 0x3250527394503250527390535341504140313250715452735471437132507154547153415041403171545471715454714371715454717154547197b8b785437571549853b7818571547150717031) = box27919_5_gram104_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x3250527394503250527390535341504140313250715452735471437132507154547153415041403171545471715454714371715454717154547197b8b785437571549853b7818571547150717031 box27919_5_gram104_run0_eq (box27919_5_gram104_run32_eq)

private def box27919_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram104_run32 0 0 3 7 (42361172280489) false).map Grid.toRows)
private def box27919_5_gram104_left : Option (Grid 12) := box27919_5_gram104_leftRows.map Grid.ofRows
private theorem box27919_5_gram104_left_eq : splitChild? row27919Orientation.signs box27919_5_gram104_run32 0 0 3 7 (42361172280489) false = box27919_5_gram104_left := by decide +kernel

private def box27919_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram104_run32 0 0 3 7 (42361172280489) true).map Grid.toRows)
private def box27919_5_gram104_right : Option (Grid 12) := box27919_5_gram104_rightRows.map Grid.ofRows
private theorem box27919_5_gram104_right_eq : splitChild? row27919Orientation.signs box27919_5_gram104_run32 0 0 3 7 (42361172280489) true = box27919_5_gram104_right := by decide +kernel

private def box27919_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram104_left.bind (run row27919Orientation.signs 18 0x92a5a295a574a27452739253a791534142503250a1945273917350739753537143717031))).map Grid.toRows)
private def box27919_5_gram105_run0 : Option (Grid 12) := box27919_5_gram105_run0Rows.map Grid.ofRows
private theorem box27919_5_gram105_run0_eq : (box27919_5_gram104_left.bind (run row27919Orientation.signs 18 0x92a5a295a574a27452739253a791534142503250a1945273917350739753537143717031)) = box27919_5_gram105_run0 := by decide +kernel

private theorem box27919_5_gram105_run : box27919_5_gram104_left.bind (run row27919Orientation.signs 18 0x92a5a295a574a27452739253a791534142503250a1945273917350739753537143717031) = box27919_5_gram105_run0 :=
  box27919_5_gram105_run0_eq

def box27919_5_gram105 : Tree 12 := .close 18 0x92a5a295a574a27452739253a791534142503250a1945273917350739753537143717031
private theorem box27919_5_gram105_checked : box27919_5_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram104_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram105_run (by decide +kernel)

private def box27919_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram104_right.bind (run row27919Orientation.signs 31 0xa354a593a352a2313250213032a5a395a194a57452732173a79194503250a194527391739753945391539053534150414031327094509053537143717031))).map Grid.toRows)
private def box27919_5_gram106_run0 : Option (Grid 12) := box27919_5_gram106_run0Rows.map Grid.ofRows
private theorem box27919_5_gram106_run0_eq : (box27919_5_gram104_right.bind (run row27919Orientation.signs 31 0xa354a593a352a2313250213032a5a395a194a57452732173a79194503250a194527391739753945391539053534150414031327094509053537143717031)) = box27919_5_gram106_run0 := by decide +kernel

private theorem box27919_5_gram106_run : box27919_5_gram104_right.bind (run row27919Orientation.signs 31 0xa354a593a352a2313250213032a5a395a194a57452732173a79194503250a194527391739753945391539053534150414031327094509053537143717031) = box27919_5_gram106_run0 :=
  box27919_5_gram106_run0_eq

def box27919_5_gram106 : Tree 12 := .close 31 0xa354a593a352a2313250213032a5a395a194a57452732173a79194503250a194527391739753945391539053534150414031327094509053537143717031
private theorem box27919_5_gram106_checked : box27919_5_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram104_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram106_run (by decide +kernel)

def box27919_5_gram104 : Tree 12 := .split 39 0x3250527394503250527390535341504140313250715452735471437132507154547153415041403171545471715454714371715454717154547197b8b785437571549853b7818571547150717031 3 7 (42361172280489) box27919_5_gram105 box27919_5_gram106
private theorem box27919_5_gram104_checked : box27919_5_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram103_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram104_run box27919_5_gram104_left_eq box27919_5_gram104_right_eq box27919_5_gram105_checked box27919_5_gram106_checked

private def box27919_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram103_right.bind (run row27919Orientation.signs 16 0x7154978354718271715454717154547171545471715454714375715454715371))).map Grid.toRows)
private def box27919_5_gram107_run0 : Option (Grid 12) := box27919_5_gram107_run0Rows.map Grid.ofRows
private theorem box27919_5_gram107_run0_eq : (box27919_5_gram103_right.bind (run row27919Orientation.signs 16 0x7154978354718271715454717154547171545471715454714375715454715371)) = box27919_5_gram107_run0 := by decide +kernel

private theorem box27919_5_gram107_run : box27919_5_gram103_right.bind (run row27919Orientation.signs 16 0x7154978354718271715454717154547171545471715454714375715454715371) = box27919_5_gram107_run0 :=
  box27919_5_gram107_run0_eq

private def box27919_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram107_run0 0 0 3 7 (89116408366095) false).map Grid.toRows)
private def box27919_5_gram107_left : Option (Grid 12) := box27919_5_gram107_leftRows.map Grid.ofRows
private theorem box27919_5_gram107_left_eq : splitChild? row27919Orientation.signs box27919_5_gram107_run0 0 0 3 7 (89116408366095) false = box27919_5_gram107_left := by decide +kernel

private def box27919_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram107_run0 0 0 3 7 (89116408366095) true).map Grid.toRows)
private def box27919_5_gram107_right : Option (Grid 12) := box27919_5_gram107_rightRows.map Grid.ofRows
private theorem box27919_5_gram107_right_eq : splitChild? row27919Orientation.signs box27919_5_gram107_run0 0 0 3 7 (89116408366095) true = box27919_5_gram107_right := by decide +kernel

private def box27919_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram107_left.bind (run row27919Orientation.signs 9 0x978398715341917381739753537143717031))).map Grid.toRows)
private def box27919_5_gram108_run0 : Option (Grid 12) := box27919_5_gram108_run0Rows.map Grid.ofRows
private theorem box27919_5_gram108_run0_eq : (box27919_5_gram107_left.bind (run row27919Orientation.signs 9 0x978398715341917381739753537143717031)) = box27919_5_gram108_run0 := by decide +kernel

private theorem box27919_5_gram108_run : box27919_5_gram107_left.bind (run row27919Orientation.signs 9 0x978398715341917381739753537143717031) = box27919_5_gram108_run0 :=
  box27919_5_gram108_run0_eq

private def box27919_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram108_run0 0 0 3 7 (77427599344693) false).map Grid.toRows)
private def box27919_5_gram108_left : Option (Grid 12) := box27919_5_gram108_leftRows.map Grid.ofRows
private theorem box27919_5_gram108_left_eq : splitChild? row27919Orientation.signs box27919_5_gram108_run0 0 0 3 7 (77427599344693) false = box27919_5_gram108_left := by decide +kernel

private def box27919_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram108_run0 0 0 3 7 (77427599344693) true).map Grid.toRows)
private def box27919_5_gram108_right : Option (Grid 12) := box27919_5_gram108_rightRows.map Grid.ofRows
private theorem box27919_5_gram108_right_eq : splitChild? row27919Orientation.signs box27919_5_gram108_run0 0 0 3 7 (77427599344693) true = box27919_5_gram108_right := by decide +kernel

private def box27919_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram108_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_5_gram109_run0 : Option (Grid 12) := box27919_5_gram109_run0Rows.map Grid.ofRows
private theorem box27919_5_gram109_run0_eq : (box27919_5_gram108_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031)) = box27919_5_gram109_run0 := by decide +kernel

private theorem box27919_5_gram109_run : box27919_5_gram108_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031) = box27919_5_gram109_run0 :=
  box27919_5_gram109_run0_eq

def box27919_5_gram109 : Tree 12 := .close 11 0x32a5a395a574a7913270a19491739753945343717031
private theorem box27919_5_gram109_checked : box27919_5_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram109_run (by decide +kernel)

private def box27919_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram108_right.bind (run row27919Orientation.signs 27 0x42a992a5a29592a4a574a274527394539253a7914271534121803270a194978382735273917380739753945342535371437170313270))).map Grid.toRows)
private def box27919_5_gram110_run0 : Option (Grid 12) := box27919_5_gram110_run0Rows.map Grid.ofRows
private theorem box27919_5_gram110_run0_eq : (box27919_5_gram108_right.bind (run row27919Orientation.signs 27 0x42a992a5a29592a4a574a274527394539253a7914271534121803270a194978382735273917380739753945342535371437170313270)) = box27919_5_gram110_run0 := by decide +kernel

private theorem box27919_5_gram110_run : box27919_5_gram108_right.bind (run row27919Orientation.signs 27 0x42a992a5a29592a4a574a274527394539253a7914271534121803270a194978382735273917380739753945342535371437170313270) = box27919_5_gram110_run0 :=
  box27919_5_gram110_run0_eq

def box27919_5_gram110 : Tree 12 := .close 27 0x42a992a5a29592a4a574a274527394539253a7914271534121803270a194978382735273917380739753945342535371437170313270
private theorem box27919_5_gram110_checked : box27919_5_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram110_run (by decide +kernel)

def box27919_5_gram108 : Tree 12 := .split 9 0x978398715341917381739753537143717031 3 7 (77427599344693) box27919_5_gram109 box27919_5_gram110
private theorem box27919_5_gram108_checked : box27919_5_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram107_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram108_run box27919_5_gram108_left_eq box27919_5_gram108_right_eq box27919_5_gram109_checked box27919_5_gram110_checked

private def box27919_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram107_right.bind (run row27919Orientation.signs 20 0x82712180b4758271218082712180b785857184718271403121808270817321738073b75343717031))).map Grid.toRows)
private def box27919_5_gram111_run0 : Option (Grid 12) := box27919_5_gram111_run0Rows.map Grid.ofRows
private theorem box27919_5_gram111_run0_eq : (box27919_5_gram107_right.bind (run row27919Orientation.signs 20 0x82712180b4758271218082712180b785857184718271403121808270817321738073b75343717031)) = box27919_5_gram111_run0 := by decide +kernel

private theorem box27919_5_gram111_run : box27919_5_gram107_right.bind (run row27919Orientation.signs 20 0x82712180b4758271218082712180b785857184718271403121808270817321738073b75343717031) = box27919_5_gram111_run0 :=
  box27919_5_gram111_run0_eq

private def box27919_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram111_run0 0 0 3 7 (100805217387496) false).map Grid.toRows)
private def box27919_5_gram111_left : Option (Grid 12) := box27919_5_gram111_leftRows.map Grid.ofRows
private theorem box27919_5_gram111_left_eq : splitChild? row27919Orientation.signs box27919_5_gram111_run0 0 0 3 7 (100805217387496) false = box27919_5_gram111_left := by decide +kernel

private def box27919_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram111_run0 0 0 3 7 (100805217387496) true).map Grid.toRows)
private def box27919_5_gram111_right : Option (Grid 12) := box27919_5_gram111_rightRows.map Grid.ofRows
private theorem box27919_5_gram111_right_eq : splitChild? row27919Orientation.signs box27919_5_gram111_run0 0 0 3 7 (100805217387496) true = box27919_5_gram111_right := by decide +kernel

private def box27919_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram111_left.bind (run row27919Orientation.signs 15 0x208660828271218060b5b084817380735043658260728271507170312180))).map Grid.toRows)
private def box27919_5_gram112_run0 : Option (Grid 12) := box27919_5_gram112_run0Rows.map Grid.ofRows
private theorem box27919_5_gram112_run0_eq : (box27919_5_gram111_left.bind (run row27919Orientation.signs 15 0x208660828271218060b5b084817380735043658260728271507170312180)) = box27919_5_gram112_run0 := by decide +kernel

private theorem box27919_5_gram112_run : box27919_5_gram111_left.bind (run row27919Orientation.signs 15 0x208660828271218060b5b084817380735043658260728271507170312180) = box27919_5_gram112_run0 :=
  box27919_5_gram112_run0_eq

def box27919_5_gram112 : Tree 12 := .close 15 0x208660828271218060b5b084817380735043658260728271507170312180
private theorem box27919_5_gram112_checked : box27919_5_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram111_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram112_run (by decide +kernel)

private def box27919_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram111_right.bind (run row27919Orientation.signs 16 0x708380628271218060b5b0848173807350436582607243718271507170312180))).map Grid.toRows)
private def box27919_5_gram113_run0 : Option (Grid 12) := box27919_5_gram113_run0Rows.map Grid.ofRows
private theorem box27919_5_gram113_run0_eq : (box27919_5_gram111_right.bind (run row27919Orientation.signs 16 0x708380628271218060b5b0848173807350436582607243718271507170312180)) = box27919_5_gram113_run0 := by decide +kernel

private theorem box27919_5_gram113_run : box27919_5_gram111_right.bind (run row27919Orientation.signs 16 0x708380628271218060b5b0848173807350436582607243718271507170312180) = box27919_5_gram113_run0 :=
  box27919_5_gram113_run0_eq

def box27919_5_gram113 : Tree 12 := .close 16 0x708380628271218060b5b0848173807350436582607243718271507170312180
private theorem box27919_5_gram113_checked : box27919_5_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram111_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram113_run (by decide +kernel)

def box27919_5_gram111 : Tree 12 := .split 20 0x82712180b4758271218082712180b785857184718271403121808270817321738073b75343717031 3 7 (100805217387496) box27919_5_gram112 box27919_5_gram113
private theorem box27919_5_gram111_checked : box27919_5_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram107_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram111_run box27919_5_gram111_left_eq box27919_5_gram111_right_eq box27919_5_gram112_checked box27919_5_gram113_checked

def box27919_5_gram107 : Tree 12 := .split 16 0x7154978354718271715454717154547171545471715454714375715454715371 3 7 (89116408366095) box27919_5_gram108 box27919_5_gram111
private theorem box27919_5_gram107_checked : box27919_5_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram103_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram107_run box27919_5_gram107_left_eq box27919_5_gram107_right_eq box27919_5_gram108_checked box27919_5_gram111_checked

def box27919_5_gram103 : Tree 12 := .split 7 0x7154547171545471854171545471 3 7 (65738790323292) box27919_5_gram104 box27919_5_gram107
theorem box27919_5_gram103_checked : box27919_5_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram103_run box27919_5_gram103_left_eq box27919_5_gram103_right_eq box27919_5_gram104_checked box27919_5_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
