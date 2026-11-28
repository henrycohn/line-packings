module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram543_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_8_gram563_run0 : Option (Grid 12) := box27686_8_gram563_run0Rows.map Grid.ofRows
private theorem box27686_8_gram563_run0_eq : (box27686_8_gram543_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_8_gram563_run0 := by decide +kernel

private theorem box27686_8_gram563_run : box27686_8_gram543_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_8_gram563_run0 :=
  box27686_8_gram563_run0_eq

private def box27686_8_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram563_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
private def box27686_8_gram563_left : Option (Grid 12) := box27686_8_gram563_leftRows.map Grid.ofRows
private theorem box27686_8_gram563_left_eq : splitChild? row27686Orientation.signs box27686_8_gram563_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram563_left := by decide +kernel

private def box27686_8_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram563_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
private def box27686_8_gram563_right : Option (Grid 12) := box27686_8_gram563_rightRows.map Grid.ofRows
private theorem box27686_8_gram563_right_eq : splitChild? row27686Orientation.signs box27686_8_gram563_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram563_right := by decide +kernel

private def box27686_8_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram563_left.bind (run row27686Orientation.signs 9 0x817481738490984084a7807387a1a4717031))).map Grid.toRows)
private def box27686_8_gram564_run0 : Option (Grid 12) := box27686_8_gram564_run0Rows.map Grid.ofRows
private theorem box27686_8_gram564_run0_eq : (box27686_8_gram563_left.bind (run row27686Orientation.signs 9 0x817481738490984084a7807387a1a4717031)) = box27686_8_gram564_run0 := by decide +kernel

private theorem box27686_8_gram564_run : box27686_8_gram563_left.bind (run row27686Orientation.signs 9 0x817481738490984084a7807387a1a4717031) = box27686_8_gram564_run0 :=
  box27686_8_gram564_run0_eq

def box27686_8_gram564 : Tree 12 := .close 9 0x817481738490984084a7807387a1a4717031
private theorem box27686_8_gram564_checked : box27686_8_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram564_run (by decide +kernel)

private def box27686_8_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram563_right.bind (run row27686Orientation.signs 7 0x9230327070818173807370818073))).map Grid.toRows)
private def box27686_8_gram565_run0 : Option (Grid 12) := box27686_8_gram565_run0Rows.map Grid.ofRows
private theorem box27686_8_gram565_run0_eq : (box27686_8_gram563_right.bind (run row27686Orientation.signs 7 0x9230327070818173807370818073)) = box27686_8_gram565_run0 := by decide +kernel

private theorem box27686_8_gram565_run : box27686_8_gram563_right.bind (run row27686Orientation.signs 7 0x9230327070818173807370818073) = box27686_8_gram565_run0 :=
  box27686_8_gram565_run0_eq

private def box27686_8_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram565_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram565_left : Option (Grid 12) := box27686_8_gram565_leftRows.map Grid.ofRows
private theorem box27686_8_gram565_left_eq : splitChild? row27686Orientation.signs box27686_8_gram565_run0 0 0 1 10 (41348115526885) false = box27686_8_gram565_left := by decide +kernel

private def box27686_8_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram565_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram565_right : Option (Grid 12) := box27686_8_gram565_rightRows.map Grid.ofRows
private theorem box27686_8_gram565_right_eq : splitChild? row27686Orientation.signs box27686_8_gram565_run0 0 0 1 10 (41348115526885) true = box27686_8_gram565_right := by decide +kernel

private def box27686_8_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram565_left.bind (run row27686Orientation.signs 14 0x7653637287a17081327081738073765363727081807387a175a1a471))).map Grid.toRows)
private def box27686_8_gram566_run0 : Option (Grid 12) := box27686_8_gram566_run0Rows.map Grid.ofRows
private theorem box27686_8_gram566_run0_eq : (box27686_8_gram565_left.bind (run row27686Orientation.signs 14 0x7653637287a17081327081738073765363727081807387a175a1a471)) = box27686_8_gram566_run0 := by decide +kernel

private theorem box27686_8_gram566_run : box27686_8_gram565_left.bind (run row27686Orientation.signs 14 0x7653637287a17081327081738073765363727081807387a175a1a471) = box27686_8_gram566_run0 :=
  box27686_8_gram566_run0_eq

private def box27686_8_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram566_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram566_left : Option (Grid 12) := box27686_8_gram566_leftRows.map Grid.ofRows
private theorem box27686_8_gram566_left_eq : splitChild? row27686Orientation.signs box27686_8_gram566_run0 0 0 3 7 (97007395969161) false = box27686_8_gram566_left := by decide +kernel

private def box27686_8_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram566_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram566_right : Option (Grid 12) := box27686_8_gram566_rightRows.map Grid.ofRows
private theorem box27686_8_gram566_right_eq : splitChild? row27686Orientation.signs box27686_8_gram566_run0 0 0 3 7 (97007395969161) true = box27686_8_gram566_right := by decide +kernel

private def box27686_8_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram566_left.bind (run row27686Orientation.signs 11 0x84738173807376536372327098307653637270313270))).map Grid.toRows)
private def box27686_8_gram567_run0 : Option (Grid 12) := box27686_8_gram567_run0Rows.map Grid.ofRows
private theorem box27686_8_gram567_run0_eq : (box27686_8_gram566_left.bind (run row27686Orientation.signs 11 0x84738173807376536372327098307653637270313270)) = box27686_8_gram567_run0 := by decide +kernel

private theorem box27686_8_gram567_run : box27686_8_gram566_left.bind (run row27686Orientation.signs 11 0x84738173807376536372327098307653637270313270) = box27686_8_gram567_run0 :=
  box27686_8_gram567_run0_eq

private def box27686_8_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram567_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram567_left : Option (Grid 12) := box27686_8_gram567_leftRows.map Grid.ofRows
private theorem box27686_8_gram567_left_eq : splitChild? row27686Orientation.signs box27686_8_gram567_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram567_left := by decide +kernel

private def box27686_8_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram567_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram567_right : Option (Grid 12) := box27686_8_gram567_rightRows.map Grid.ofRows
private theorem box27686_8_gram567_right_eq : splitChild? row27686Orientation.signs box27686_8_gram567_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram567_right := by decide +kernel

private def box27686_8_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram567_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_8_gram568_run0 : Option (Grid 12) := box27686_8_gram568_run0Rows.map Grid.ofRows
private theorem box27686_8_gram568_run0_eq : (box27686_8_gram567_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_8_gram568_run0 := by decide +kernel

private theorem box27686_8_gram568_run : box27686_8_gram567_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_8_gram568_run0 :=
  box27686_8_gram568_run0_eq

def box27686_8_gram568 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_8_gram568_checked : box27686_8_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram567_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram568_run (by decide +kernel)

private def box27686_8_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram567_right.bind (run row27686Orientation.signs 31 0x32103287218782b6b253b3a8b586864064a5857352732173a653408185418490637032706320321021737653607275a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_8_gram569_run0 : Option (Grid 12) := box27686_8_gram569_run0Rows.map Grid.ofRows
private theorem box27686_8_gram569_run0_eq : (box27686_8_gram567_right.bind (run row27686Orientation.signs 31 0x32103287218782b6b253b3a8b586864064a5857352732173a653408185418490637032706320321021737653607275a184a1a4715471a371537175417031)) = box27686_8_gram569_run0 := by decide +kernel

private theorem box27686_8_gram569_run : box27686_8_gram567_right.bind (run row27686Orientation.signs 31 0x32103287218782b6b253b3a8b586864064a5857352732173a653408185418490637032706320321021737653607275a184a1a4715471a371537175417031) = box27686_8_gram569_run0 :=
  box27686_8_gram569_run0_eq

def box27686_8_gram569 : Tree 12 := .close 31 0x32103287218782b6b253b3a8b586864064a5857352732173a653408185418490637032706320321021737653607275a184a1a4715471a371537175417031
private theorem box27686_8_gram569_checked : box27686_8_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram567_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram569_run (by decide +kernel)

def box27686_8_gram567 : Tree 12 := .split 11 0x84738173807376536372327098307653637270313270 1 7 (-29626527727398) box27686_8_gram568 box27686_8_gram569
private theorem box27686_8_gram567_checked : box27686_8_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram567_run box27686_8_gram567_left_eq box27686_8_gram567_right_eq box27686_8_gram568_checked box27686_8_gram569_checked

private def box27686_8_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram566_right.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a17081408164518541983190318031849032709183b0835273817380737653637287a184a154a17081408180318490918032709830b3a8a983b78384738173a0738073765363729871a371973170313270))).map Grid.toRows)
private def box27686_8_gram570_run0 : Option (Grid 12) := box27686_8_gram570_run0Rows.map Grid.ofRows
private theorem box27686_8_gram570_run0_eq : (box27686_8_gram566_right.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a17081408164518541983190318031849032709183b0835273817380737653637287a184a154a17081408180318490918032709830b3a8a983b78384738173a0738073765363729871a371973170313270)) = box27686_8_gram570_run0 := by decide +kernel

private def box27686_8_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram570_run0.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a170814081645185419831903180318490))).map Grid.toRows)
private def box27686_8_gram570_run32 : Option (Grid 12) := box27686_8_gram570_run32Rows.map Grid.ofRows
private theorem box27686_8_gram570_run32_eq : (box27686_8_gram570_run0.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a170814081645185419831903180318490)) = box27686_8_gram570_run32 := by decide +kernel

private def box27686_8_gram570_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram570_run32.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a0818490637032708640))).map Grid.toRows)
private def box27686_8_gram570_run64 : Option (Grid 12) := box27686_8_gram570_run64Rows.map Grid.ofRows
private theorem box27686_8_gram570_run64_eq : (box27686_8_gram570_run32.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a0818490637032708640)) = box27686_8_gram570_run64 := by decide +kernel

private def box27686_8_gram570_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram570_run64.bind (run row27686Orientation.signs 30 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b5865286))).map Grid.toRows)
private def box27686_8_gram570_run96 : Option (Grid 12) := box27686_8_gram570_run96Rows.map Grid.ofRows
private theorem box27686_8_gram570_run96_eq : (box27686_8_gram570_run64.bind (run row27686Orientation.signs 30 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b5865286)) = box27686_8_gram570_run96 := by decide +kernel

private theorem box27686_8_gram570_run : box27686_8_gram566_right.bind (run row27686Orientation.signs 126 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a17081408164518541983190318031849032709183b0835273817380737653637287a184a154a17081408180318490918032709830b3a8a983b78384738173a0738073765363729871a371973170313270) = box27686_8_gram570_run96 :=
  run_from_eq row27686Orientation.signs 32 94 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a17081408164518541983190318031849032709183b0835273817380737653637287a184a154a17081408180318490918032709830b3a8a983b78384738173a0738073765363729871a371973170313270 box27686_8_gram570_run0_eq (run_from_eq row27686Orientation.signs 32 62 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a170814081645185419831903180318490 box27686_8_gram570_run32_eq (run_from_eq row27686Orientation.signs 32 30 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a0818490637032708640 box27686_8_gram570_run64_eq (box27686_8_gram570_run96_eq)))

def box27686_8_gram570 : Tree 12 := .close 126 0x82b6b2818271b190b25086402130321064873287218782b6b58660846453b2535043b062763264518640b398b098b2976387438761876087b586528664a582732173a6537632b781983192a043906370864063b996b8608764a5a974b1939783b18391838573a653763254a182a150a1a481a081849063703270864063b996b8b39864a5a6537653607284a154a1a48170814081a27180318490637086408173217376536372607287a184a17081408164518541983190318031849032709183b0835273817380737653637287a184a154a17081408180318490918032709830b3a8a983b78384738173a0738073765363729871a371973170313270
private theorem box27686_8_gram570_checked : box27686_8_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram566_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram570_run (by decide +kernel)

def box27686_8_gram566 : Tree 12 := .split 14 0x7653637287a17081327081738073765363727081807387a175a1a471 3 7 (97007395969161) box27686_8_gram567 box27686_8_gram570
private theorem box27686_8_gram566_checked : box27686_8_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram565_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram566_run box27686_8_gram566_left_eq box27686_8_gram566_right_eq box27686_8_gram567_checked box27686_8_gram570_checked

private theorem box27686_8_gram571_run : box27686_8_gram565_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram565_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram565_right

private def box27686_8_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram565_right 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram571_left : Option (Grid 12) := box27686_8_gram571_leftRows.map Grid.ofRows
private theorem box27686_8_gram571_left_eq : splitChild? row27686Orientation.signs box27686_8_gram565_right 0 0 3 7 (97007395969161) false = box27686_8_gram571_left := by decide +kernel

private def box27686_8_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram565_right 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram571_right : Option (Grid 12) := box27686_8_gram571_rightRows.map Grid.ofRows
private theorem box27686_8_gram571_right_eq : splitChild? row27686Orientation.signs box27686_8_gram565_right 0 0 3 7 (97007395969161) true = box27686_8_gram571_right := by decide +kernel

private def box27686_8_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram571_left.bind (run row27686Orientation.signs 3 0x983080737031))).map Grid.toRows)
private def box27686_8_gram572_run0 : Option (Grid 12) := box27686_8_gram572_run0Rows.map Grid.ofRows
private theorem box27686_8_gram572_run0_eq : (box27686_8_gram571_left.bind (run row27686Orientation.signs 3 0x983080737031)) = box27686_8_gram572_run0 := by decide +kernel

private theorem box27686_8_gram572_run : box27686_8_gram571_left.bind (run row27686Orientation.signs 3 0x983080737031) = box27686_8_gram572_run0 :=
  box27686_8_gram572_run0_eq

private def box27686_8_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram572_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram572_left : Option (Grid 12) := box27686_8_gram572_leftRows.map Grid.ofRows
private theorem box27686_8_gram572_left_eq : splitChild? row27686Orientation.signs box27686_8_gram572_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram572_left := by decide +kernel

private def box27686_8_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram572_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram572_right : Option (Grid 12) := box27686_8_gram572_rightRows.map Grid.ofRows
private theorem box27686_8_gram572_right_eq : splitChild? row27686Orientation.signs box27686_8_gram572_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram572_right := by decide +kernel

private def box27686_8_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram572_left.bind (run row27686Orientation.signs 17 0x97819871974171949174819397839183817387a198719731918091749783817387a1))).map Grid.toRows)
private def box27686_8_gram573_run0 : Option (Grid 12) := box27686_8_gram573_run0Rows.map Grid.ofRows
private theorem box27686_8_gram573_run0_eq : (box27686_8_gram572_left.bind (run row27686Orientation.signs 17 0x97819871974171949174819397839183817387a198719731918091749783817387a1)) = box27686_8_gram573_run0 := by decide +kernel

private theorem box27686_8_gram573_run : box27686_8_gram572_left.bind (run row27686Orientation.signs 17 0x97819871974171949174819397839183817387a198719731918091749783817387a1) = box27686_8_gram573_run0 :=
  box27686_8_gram573_run0_eq

def box27686_8_gram573 : Tree 12 := .close 17 0x97819871974171949174819397839183817387a198719731918091749783817387a1
private theorem box27686_8_gram573_checked : box27686_8_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram573_run (by decide +kernel)

private def box27686_8_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram572_right.bind (run row27686Orientation.signs 13 0x607276536320857153718490327084738173607287a175a17031))).map Grid.toRows)
private def box27686_8_gram574_run0 : Option (Grid 12) := box27686_8_gram574_run0Rows.map Grid.ofRows
private theorem box27686_8_gram574_run0_eq : (box27686_8_gram572_right.bind (run row27686Orientation.signs 13 0x607276536320857153718490327084738173607287a175a17031)) = box27686_8_gram574_run0 := by decide +kernel

private theorem box27686_8_gram574_run : box27686_8_gram572_right.bind (run row27686Orientation.signs 13 0x607276536320857153718490327084738173607287a175a17031) = box27686_8_gram574_run0 :=
  box27686_8_gram574_run0_eq

private def box27686_8_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram574_run0 0 0 1 10 (53069703326372) false).map Grid.toRows)
private def box27686_8_gram574_left : Option (Grid 12) := box27686_8_gram574_leftRows.map Grid.ofRows
private theorem box27686_8_gram574_left_eq : splitChild? row27686Orientation.signs box27686_8_gram574_run0 0 0 1 10 (53069703326372) false = box27686_8_gram574_left := by decide +kernel

private def box27686_8_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram574_run0 0 0 1 10 (53069703326372) true).map Grid.toRows)
private def box27686_8_gram574_right : Option (Grid 12) := box27686_8_gram574_rightRows.map Grid.ofRows
private theorem box27686_8_gram574_right_eq : splitChild? row27686Orientation.signs box27686_8_gram574_run0 0 0 1 10 (53069703326372) true = box27686_8_gram574_right := by decide +kernel

private def box27686_8_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram574_left.bind (run row27686Orientation.signs 32 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5527381738073a6536372607287a185a184a140815371645184909180864064a561a5a6858573827381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram575_run0 : Option (Grid 12) := box27686_8_gram575_run0Rows.map Grid.ofRows
private theorem box27686_8_gram575_run0_eq : (box27686_8_gram574_left.bind (run row27686Orientation.signs 32 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5527381738073a6536372607287a185a184a140815371645184909180864064a561a5a6858573827381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_8_gram575_run0 := by decide +kernel

private def box27686_8_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram575_run0.bind (run row27686Orientation.signs 22 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5))).map Grid.toRows)
private def box27686_8_gram575_run32 : Option (Grid 12) := box27686_8_gram575_run32Rows.map Grid.ofRows
private theorem box27686_8_gram575_run32_eq : (box27686_8_gram575_run0.bind (run row27686Orientation.signs 22 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5)) = box27686_8_gram575_run32 := by decide +kernel

private theorem box27686_8_gram575_run : box27686_8_gram574_left.bind (run row27686Orientation.signs 54 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5527381738073a6536372607287a185a184a140815371645184909180864064a561a5a6858573827381738073a653765387a185a175a184a154a1a471a3716320) = box27686_8_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5527381738073a6536372607287a185a184a140815371645184909180864064a561a5a6858573827381738073a653765387a185a175a184a154a1a471a3716320 box27686_8_gram575_run0_eq (box27686_8_gram575_run32_eq)

def box27686_8_gram575 : Tree 12 := .close 54 0x409898b6867396536352763284a140819541637096b863876087528682659183607276329840864063a864a5527381738073a6536372607287a185a184a140815371645184909180864064a561a5a6858573827381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_8_gram575_checked : box27686_8_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram575_run (by decide +kernel)

private def box27686_8_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram574_right.bind (run row27686Orientation.signs 32 0x98b6867396536352967196b863875286867561757632954163a8918382739173a653635298408640632064a597835273607287a184a14081537164518490984061a5a685857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram576_run0 : Option (Grid 12) := box27686_8_gram576_run0Rows.map Grid.ofRows
private theorem box27686_8_gram576_run0_eq : (box27686_8_gram574_right.bind (run row27686Orientation.signs 32 0x98b6867396536352967196b863875286867561757632954163a8918382739173a653635298408640632064a597835273607287a184a14081537164518490984061a5a685857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_8_gram576_run0 := by decide +kernel

private def box27686_8_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram576_run0.bind (run row27686Orientation.signs 15 0x98b6867396536352967196b863875286867561757632954163a891838273))).map Grid.toRows)
private def box27686_8_gram576_run32 : Option (Grid 12) := box27686_8_gram576_run32Rows.map Grid.ofRows
private theorem box27686_8_gram576_run32_eq : (box27686_8_gram576_run0.bind (run row27686Orientation.signs 15 0x98b6867396536352967196b863875286867561757632954163a891838273)) = box27686_8_gram576_run32 := by decide +kernel

private theorem box27686_8_gram576_run : box27686_8_gram574_right.bind (run row27686Orientation.signs 47 0x98b6867396536352967196b863875286867561757632954163a8918382739173a653635298408640632064a597835273607287a184a14081537164518490984061a5a685857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_8_gram576_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6867396536352967196b863875286867561757632954163a8918382739173a653635298408640632064a597835273607287a184a14081537164518490984061a5a685857381738073a653765387a185a175a184a154a1a471a3716320 box27686_8_gram576_run0_eq (box27686_8_gram576_run32_eq)

def box27686_8_gram576 : Tree 12 := .close 47 0x98b6867396536352967196b863875286867561757632954163a8918382739173a653635298408640632064a597835273607287a184a14081537164518490984061a5a685857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_8_gram576_checked : box27686_8_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram574_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram576_run (by decide +kernel)

def box27686_8_gram574 : Tree 12 := .split 13 0x607276536320857153718490327084738173607287a175a17031 1 10 (53069703326372) box27686_8_gram575 box27686_8_gram576
private theorem box27686_8_gram574_checked : box27686_8_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram574_run box27686_8_gram574_left_eq box27686_8_gram574_right_eq box27686_8_gram575_checked box27686_8_gram576_checked

def box27686_8_gram572 : Tree 12 := .split 3 0x983080737031 1 7 (-29626527727398) box27686_8_gram573 box27686_8_gram574
private theorem box27686_8_gram572_checked : box27686_8_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram571_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram572_run box27686_8_gram572_left_eq box27686_8_gram572_right_eq box27686_8_gram573_checked box27686_8_gram574_checked

private def box27686_8_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram571_right.bind (run row27686Orientation.signs 12 0x847343904081849098308473817387a19180817380737031))).map Grid.toRows)
private def box27686_8_gram577_run0 : Option (Grid 12) := box27686_8_gram577_run0Rows.map Grid.ofRows
private theorem box27686_8_gram577_run0_eq : (box27686_8_gram571_right.bind (run row27686Orientation.signs 12 0x847343904081849098308473817387a19180817380737031)) = box27686_8_gram577_run0 := by decide +kernel

private theorem box27686_8_gram577_run : box27686_8_gram571_right.bind (run row27686Orientation.signs 12 0x847343904081849098308473817387a19180817380737031) = box27686_8_gram577_run0 :=
  box27686_8_gram577_run0_eq

private def box27686_8_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram577_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram577_left : Option (Grid 12) := box27686_8_gram577_leftRows.map Grid.ofRows
private theorem box27686_8_gram577_left_eq : splitChild? row27686Orientation.signs box27686_8_gram577_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram577_left := by decide +kernel

private def box27686_8_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram577_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram577_right : Option (Grid 12) := box27686_8_gram577_rightRows.map Grid.ofRows
private theorem box27686_8_gram577_right_eq : splitChild? row27686Orientation.signs box27686_8_gram577_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram577_right := by decide +kernel

private def box27686_8_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram577_left.bind (run row27686Orientation.signs 12 0x87a187418490984081748173807387a184a1a47170318490))).map Grid.toRows)
private def box27686_8_gram578_run0 : Option (Grid 12) := box27686_8_gram578_run0Rows.map Grid.ofRows
private theorem box27686_8_gram578_run0_eq : (box27686_8_gram577_left.bind (run row27686Orientation.signs 12 0x87a187418490984081748173807387a184a1a47170318490)) = box27686_8_gram578_run0 := by decide +kernel

private theorem box27686_8_gram578_run : box27686_8_gram577_left.bind (run row27686Orientation.signs 12 0x87a187418490984081748173807387a184a1a47170318490) = box27686_8_gram578_run0 :=
  box27686_8_gram578_run0_eq

def box27686_8_gram578 : Tree 12 := .close 12 0x87a187418490984081748173807387a184a1a47170318490
private theorem box27686_8_gram578_checked : box27686_8_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram578_run (by decide +kernel)

private def box27686_8_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram577_right.bind (run row27686Orientation.signs 21 0x607276536320607276534081857153718490327063208073607287a175a184a14081a471437176517031))).map Grid.toRows)
private def box27686_8_gram579_run0 : Option (Grid 12) := box27686_8_gram579_run0Rows.map Grid.ofRows
private theorem box27686_8_gram579_run0_eq : (box27686_8_gram577_right.bind (run row27686Orientation.signs 21 0x607276536320607276534081857153718490327063208073607287a175a184a14081a471437176517031)) = box27686_8_gram579_run0 := by decide +kernel

private theorem box27686_8_gram579_run : box27686_8_gram577_right.bind (run row27686Orientation.signs 21 0x607276536320607276534081857153718490327063208073607287a175a184a14081a471437176517031) = box27686_8_gram579_run0 :=
  box27686_8_gram579_run0_eq

private def box27686_8_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram579_run0 0 0 1 10 (53069703326372) false).map Grid.toRows)
private def box27686_8_gram579_left : Option (Grid 12) := box27686_8_gram579_leftRows.map Grid.ofRows
private theorem box27686_8_gram579_left_eq : splitChild? row27686Orientation.signs box27686_8_gram579_run0 0 0 1 10 (53069703326372) false = box27686_8_gram579_left := by decide +kernel

private def box27686_8_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram579_run0 0 0 1 10 (53069703326372) true).map Grid.toRows)
private def box27686_8_gram579_right : Option (Grid 12) := box27686_8_gram579_rightRows.map Grid.ofRows
private theorem box27686_8_gram579_right_eq : splitChild? row27686Orientation.signs box27686_8_gram579_run0 0 0 1 10 (53069703326372) true = box27686_8_gram579_right := by decide +kernel

private def box27686_8_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram579_left.bind (run row27686Orientation.signs 32 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a184a1a0817081408153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram580_run0 : Option (Grid 12) := box27686_8_gram580_run0Rows.map Grid.ofRows
private theorem box27686_8_gram580_run0_eq : (box27686_8_gram579_left.bind (run row27686Orientation.signs 32 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a184a1a0817081408153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a653765387a185a175a184a154a1a471a3716320)) = box27686_8_gram580_run0 := by decide +kernel

private def box27686_8_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram580_run0.bind (run row27686Orientation.signs 32 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a1))).map Grid.toRows)
private def box27686_8_gram580_run32 : Option (Grid 12) := box27686_8_gram580_run32Rows.map Grid.ofRows
private theorem box27686_8_gram580_run32_eq : (box27686_8_gram580_run0.bind (run row27686Orientation.signs 32 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a1)) = box27686_8_gram580_run32 := by decide +kernel

private def box27686_8_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram580_run32.bind (run row27686Orientation.signs 9 0x98b686759653763263703270984096b86387))).map Grid.toRows)
private def box27686_8_gram580_run64 : Option (Grid 12) := box27686_8_gram580_run64Rows.map Grid.ofRows
private theorem box27686_8_gram580_run64_eq : (box27686_8_gram580_run32.bind (run row27686Orientation.signs 9 0x98b686759653763263703270984096b86387)) = box27686_8_gram580_run64 := by decide +kernel

private theorem box27686_8_gram580_run : box27686_8_gram579_left.bind (run row27686Orientation.signs 73 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a184a1a0817081408153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a653765387a185a175a184a154a1a471a3716320) = box27686_8_gram580_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a184a1a0817081408153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a653765387a185a175a184a154a1a471a3716320 box27686_8_gram580_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a1 box27686_8_gram580_run32_eq (box27686_8_gram580_run64_eq))

def box27686_8_gram580 : Tree 12 := .close 73 0x98b686759653763263703270984096b8638760876072763287a185a184a170814081954190318490637032709840864063b960a996b8b39864a5a685a97497839183857381738073a6537653607287a185a184a1a0817081408153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_8_gram580_checked : box27686_8_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram580_run (by decide +kernel)

private def box27686_8_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram579_right.bind (run row27686Orientation.signs 32 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081408164519840864063207653607287a184a14081547153716451849064a561a5a685a98385738173a0738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_8_gram581_run0 : Option (Grid 12) := box27686_8_gram581_run0Rows.map Grid.ofRows
private theorem box27686_8_gram581_run0_eq : (box27686_8_gram579_right.bind (run row27686Orientation.signs 32 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081408164519840864063207653607287a184a14081547153716451849064a561a5a685a98385738173a0738073a653765387a185a175a184a154a1a471a3716320)) = box27686_8_gram581_run0 := by decide +kernel

private def box27686_8_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram581_run0.bind (run row27686Orientation.signs 32 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081))).map Grid.toRows)
private def box27686_8_gram581_run32 : Option (Grid 12) := box27686_8_gram581_run32Rows.map Grid.ofRows
private theorem box27686_8_gram581_run32_eq : (box27686_8_gram581_run0.bind (run row27686Orientation.signs 32 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081)) = box27686_8_gram581_run32 := by decide +kernel

private def box27686_8_gram581_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram581_run32.bind (run row27686Orientation.signs 7 0x98b6967576328671637096b86387))).map Grid.toRows)
private def box27686_8_gram581_run64 : Option (Grid 12) := box27686_8_gram581_run64Rows.map Grid.ofRows
private theorem box27686_8_gram581_run64_eq : (box27686_8_gram581_run32.bind (run row27686Orientation.signs 7 0x98b6967576328671637096b86387)) = box27686_8_gram581_run64 := by decide +kernel

private theorem box27686_8_gram581_run : box27686_8_gram579_right.bind (run row27686Orientation.signs 71 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081408164519840864063207653607287a184a14081547153716451849064a561a5a685a98385738173a0738073a653765387a185a175a184a154a1a471a3716320) = box27686_8_gram581_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081408164519840864063207653607287a184a14081547153716451849064a561a5a685a98385738173a0738073a653765387a185a175a184a154a1a471a3716320 box27686_8_gram581_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081 box27686_8_gram581_run32_eq (box27686_8_gram581_run64_eq))

def box27686_8_gram581 : Tree 12 := .close 71 0x98b6967576328671637096b8638786756175978360727632634063a861a560846453a690849043909840634060a996b863a864a5607295419031a690864096b8a97497839183807376536072a081408164519840864063207653607287a184a14081547153716451849064a561a5a685a98385738173a0738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_8_gram581_checked : box27686_8_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram579_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram581_run (by decide +kernel)

def box27686_8_gram579 : Tree 12 := .split 21 0x607276536320607276534081857153718490327063208073607287a175a184a14081a471437176517031 1 10 (53069703326372) box27686_8_gram580 box27686_8_gram581
private theorem box27686_8_gram579_checked : box27686_8_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram577_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram579_run box27686_8_gram579_left_eq box27686_8_gram579_right_eq box27686_8_gram580_checked box27686_8_gram581_checked

def box27686_8_gram577 : Tree 12 := .split 12 0x847343904081849098308473817387a19180817380737031 1 7 (-29626527727398) box27686_8_gram578 box27686_8_gram579
private theorem box27686_8_gram577_checked : box27686_8_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram577_run box27686_8_gram577_left_eq box27686_8_gram577_right_eq box27686_8_gram578_checked box27686_8_gram579_checked

def box27686_8_gram571 : Tree 12 := .split 0 0x0 3 7 (97007395969161) box27686_8_gram572 box27686_8_gram577
private theorem box27686_8_gram571_checked : box27686_8_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram565_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram571_run box27686_8_gram571_left_eq box27686_8_gram571_right_eq box27686_8_gram572_checked box27686_8_gram577_checked

def box27686_8_gram565 : Tree 12 := .split 7 0x9230327070818173807370818073 1 10 (41348115526885) box27686_8_gram566 box27686_8_gram571
private theorem box27686_8_gram565_checked : box27686_8_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram565_run box27686_8_gram565_left_eq box27686_8_gram565_right_eq box27686_8_gram566_checked box27686_8_gram571_checked

def box27686_8_gram563 : Tree 12 := .split 2 0x84934371 1 7 (-41348115526886) box27686_8_gram564 box27686_8_gram565
theorem box27686_8_gram563_checked : box27686_8_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram543_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram563_run box27686_8_gram563_left_eq box27686_8_gram563_right_eq box27686_8_gram564_checked box27686_8_gram565_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
