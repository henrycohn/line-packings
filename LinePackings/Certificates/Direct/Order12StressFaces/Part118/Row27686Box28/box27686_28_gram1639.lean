module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1638_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031))).map Grid.toRows)
private def box27686_28_gram1639_run0 : Option (Grid 12) := box27686_28_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1639_run0_eq : (box27686_28_gram1638_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031)) = box27686_28_gram1639_run0 := by decide +kernel

private theorem box27686_28_gram1639_run : box27686_28_gram1638_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031) = box27686_28_gram1639_run0 :=
  box27686_28_gram1639_run0_eq

private def box27686_28_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1639_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1639_left : Option (Grid 12) := box27686_28_gram1639_leftRows.map Grid.ofRows
private theorem box27686_28_gram1639_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1639_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1639_left := by decide +kernel

private def box27686_28_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1639_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1639_right : Option (Grid 12) := box27686_28_gram1639_rightRows.map Grid.ofRows
private theorem box27686_28_gram1639_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1639_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1639_right := by decide +kernel

private def box27686_28_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1639_left.bind (run row27686Orientation.signs 32 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840819397839173807387a19840917481939783917384a098409783807387a18193917391749783984084a08490983084a7807387a1847187a3a073a471a371a051))).map Grid.toRows)
private def box27686_28_gram1640_run0 : Option (Grid 12) := box27686_28_gram1640_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1640_run0_eq : (box27686_28_gram1639_left.bind (run row27686Orientation.signs 32 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840819397839173807387a19840917481939783917384a098409783807387a18193917391749783984084a08490983084a7807387a1847187a3a073a471a371a051)) = box27686_28_gram1640_run0 := by decide +kernel

private def box27686_28_gram1640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1640_run0.bind (run row27686Orientation.signs 28 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840))).map Grid.toRows)
private def box27686_28_gram1640_run32 : Option (Grid 12) := box27686_28_gram1640_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1640_run32_eq : (box27686_28_gram1640_run0.bind (run row27686Orientation.signs 28 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840)) = box27686_28_gram1640_run32 := by decide +kernel

private theorem box27686_28_gram1640_run : box27686_28_gram1639_left.bind (run row27686Orientation.signs 60 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840819397839173807387a19840917481939783917384a098409783807387a18193917391749783984084a08490983084a7807387a1847187a3a073a471a371a051) = box27686_28_gram1640_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840819397839173807387a19840917481939783917384a098409783807387a18193917391749783984084a08490983084a7807387a1847187a3a073a471a371a051 box27686_28_gram1640_run0_eq (box27686_28_gram1640_run32_eq)

private def box27686_28_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1640_run32 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram1640_left : Option (Grid 12) := box27686_28_gram1640_leftRows.map Grid.ofRows
private theorem box27686_28_gram1640_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1640_run32 0 0 1 7 (-62104447762052) false = box27686_28_gram1640_left := by decide +kernel

private def box27686_28_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1640_run32 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram1640_right : Option (Grid 12) := box27686_28_gram1640_rightRows.map Grid.ofRows
private theorem box27686_28_gram1640_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1640_run32 0 0 1 7 (-62104447762052) true = box27686_28_gram1640_right := by decide +kernel

private def box27686_28_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1640_left.bind (run row27686Orientation.signs 11 0xa981a9719871973171949174819397839173817387a1))).map Grid.toRows)
private def box27686_28_gram1641_run0 : Option (Grid 12) := box27686_28_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1641_run0_eq : (box27686_28_gram1640_left.bind (run row27686Orientation.signs 11 0xa981a9719871973171949174819397839173817387a1)) = box27686_28_gram1641_run0 := by decide +kernel

private theorem box27686_28_gram1641_run : box27686_28_gram1640_left.bind (run row27686Orientation.signs 11 0xa981a9719871973171949174819397839173817387a1) = box27686_28_gram1641_run0 :=
  box27686_28_gram1641_run0_eq

def box27686_28_gram1641 : Tree 12 := .close 11 0xa981a9719871973171949174819397839173817387a1
private theorem box27686_28_gram1641_checked : box27686_28_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1640_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1641_run (by decide +kernel)

private def box27686_28_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1640_right.bind (run row27686Orientation.signs 32 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1b781a08140818471873190319840b184917481939783b183a27391732173807387a184713270b398b794917484938193978387a175a19871a371437197317031))).map Grid.toRows)
private def box27686_28_gram1642_run0 : Option (Grid 12) := box27686_28_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1642_run0_eq : (box27686_28_gram1640_right.bind (run row27686Orientation.signs 32 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1b781a08140818471873190319840b184917481939783b183a27391732173807387a184713270b398b794917484938193978387a175a19871a371437197317031)) = box27686_28_gram1642_run0 := by decide +kernel

private def box27686_28_gram1642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1642_run0.bind (run row27686Orientation.signs 30 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1))).map Grid.toRows)
private def box27686_28_gram1642_run32 : Option (Grid 12) := box27686_28_gram1642_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1642_run32_eq : (box27686_28_gram1642_run0.bind (run row27686Orientation.signs 30 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1)) = box27686_28_gram1642_run32 := by decide +kernel

private theorem box27686_28_gram1642_run : box27686_28_gram1640_right.bind (run row27686Orientation.signs 62 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1b781a08140818471873190319840b184917481939783b183a27391732173807387a184713270b398b794917484938193978387a175a19871a371437197317031) = box27686_28_gram1642_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1b781a08140818471873190319840b184917481939783b183a27391732173807387a184713270b398b794917484938193978387a175a19871a371437197317031 box27686_28_gram1642_run0_eq (box27686_28_gram1642_run32_eq)

def box27686_28_gram1642 : Tree 12 := .close 62 0x52b6b281b198b597b297b184819397838273917387a1b78195719731873192a08490a9809840b198b197b184a97491748193978352739173807387a1b781a08140818471873190319840b184917481939783b183a27391732173807387a184713270b398b794917484938193978387a175a19871a371437197317031
private theorem box27686_28_gram1642_checked : box27686_28_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1640_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1642_run (by decide +kernel)

def box27686_28_gram1640 : Tree 12 := .split 60 0x917481939783917387a198719731917481939783917387a198719731917481939783917387a198409174819397839173807387a184a09840819397839173807387a19840917481939783917384a098409783807387a18193917391749783984084a08490983084a7807387a1847187a3a073a471a371a051 1 7 (-62104447762052) box27686_28_gram1641 box27686_28_gram1642
private theorem box27686_28_gram1640_checked : box27686_28_gram1640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1639_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1640_run box27686_28_gram1640_left_eq box27686_28_gram1640_right_eq box27686_28_gram1641_checked box27686_28_gram1642_checked

private theorem box27686_28_gram1643_run : box27686_28_gram1639_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1639_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1639_right

private def box27686_28_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1639_right 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram1643_left : Option (Grid 12) := box27686_28_gram1643_leftRows.map Grid.ofRows
private theorem box27686_28_gram1643_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1639_right 0 0 1 7 (-62104447762052) false = box27686_28_gram1643_left := by decide +kernel

private def box27686_28_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1639_right 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram1643_right : Option (Grid 12) := box27686_28_gram1643_rightRows.map Grid.ofRows
private theorem box27686_28_gram1643_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1639_right 0 0 1 7 (-62104447762052) true = box27686_28_gram1643_right := by decide +kernel

private def box27686_28_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1643_left.bind (run row27686Orientation.signs 32 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b39881939173917497838073984387a184a184938193984398a084a0a9408493a9832173807340313270984084a787a380a3a073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_28_gram1644_run0 : Option (Grid 12) := box27686_28_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1644_run0_eq : (box27686_28_gram1643_left.bind (run row27686Orientation.signs 32 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b39881939173917497838073984387a184a184938193984398a084a0a9408493a9832173807340313270984084a787a380a3a073914375a1a4718471a37143717031)) = box27686_28_gram1644_run0 := by decide +kernel

private def box27686_28_gram1644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1644_run0.bind (run row27686Orientation.signs 32 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b398))).map Grid.toRows)
private def box27686_28_gram1644_run32 : Option (Grid 12) := box27686_28_gram1644_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1644_run32_eq : (box27686_28_gram1644_run0.bind (run row27686Orientation.signs 32 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b398)) = box27686_28_gram1644_run32 := by decide +kernel

private theorem box27686_28_gram1644_run : box27686_28_gram1643_left.bind (run row27686Orientation.signs 64 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b39881939173917497838073984387a184a184938193984398a084a0a9408493a9832173807340313270984084a787a380a3a073914375a1a4718471a37143717031) = box27686_28_gram1644_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b39881939173917497838073984387a184a184938193984398a084a0a9408493a9832173807340313270984084a787a380a3a073914375a1a4718471a37143717031 box27686_28_gram1644_run0_eq (box27686_28_gram1644_run32_eq)

def box27686_28_gram1644 : Tree 12 := .close 64 0x52b65273b281b571b198b18491749783b273827387a1b78187318490b398b1988193b183917390319840b398b1849174b7939783807387a184a190319840b39881939173917497838073984387a184a184938193984398a084a0a9408493a9832173807340313270984084a787a380a3a073914375a1a4718471a37143717031
private theorem box27686_28_gram1644_checked : box27686_28_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1643_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1644_run (by decide +kernel)

private def box27686_28_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1643_right.bind (run row27686Orientation.signs 25 0x765363729843847184a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_28_gram1645_run0 : Option (Grid 12) := box27686_28_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1645_run0_eq : (box27686_28_gram1643_right.bind (run row27686Orientation.signs 25 0x765363729843847184a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a371637143717031)) = box27686_28_gram1645_run0 := by decide +kernel

private theorem box27686_28_gram1645_run : box27686_28_gram1643_right.bind (run row27686Orientation.signs 25 0x765363729843847184a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a371637143717031) = box27686_28_gram1645_run0 :=
  box27686_28_gram1645_run0_eq

private def box27686_28_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1645_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram1645_left : Option (Grid 12) := box27686_28_gram1645_leftRows.map Grid.ofRows
private theorem box27686_28_gram1645_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1645_run0 0 0 3 7 (73883828969325) false = box27686_28_gram1645_left := by decide +kernel

private def box27686_28_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1645_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram1645_right : Option (Grid 12) := box27686_28_gram1645_rightRows.map Grid.ofRows
private theorem box27686_28_gram1645_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1645_run0 0 0 3 7 (73883828969325) true = box27686_28_gram1645_right := by decide +kernel

private def box27686_28_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1645_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b86175967186217621617576217632769296b8862198408273807387a1847161a592a381939173a653635292a0a9409783a2735273217387a197314031327084938193a983a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram1646_run0 : Option (Grid 12) := box27686_28_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1646_run0_eq : (box27686_28_gram1645_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b86175967186217621617576217632769296b8862198408273807387a1847161a592a381939173a653635292a0a9409783a2735273217387a197314031327084938193a983a07391436372a3715371437170313270)) = box27686_28_gram1646_run0 := by decide +kernel

private def box27686_28_gram1646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1646_run0.bind (run row27686Orientation.signs 18 0x60828072607276816081826186b996b86175967186217621617576217632769296b88621))).map Grid.toRows)
private def box27686_28_gram1646_run32 : Option (Grid 12) := box27686_28_gram1646_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1646_run32_eq : (box27686_28_gram1646_run0.bind (run row27686Orientation.signs 18 0x60828072607276816081826186b996b86175967186217621617576217632769296b88621)) = box27686_28_gram1646_run32 := by decide +kernel

private theorem box27686_28_gram1646_run : box27686_28_gram1645_left.bind (run row27686Orientation.signs 50 0x60828072607276816081826186b996b86175967186217621617576217632769296b8862198408273807387a1847161a592a381939173a653635292a0a9409783a2735273217387a197314031327084938193a983a07391436372a3715371437170313270) = box27686_28_gram1646_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x60828072607276816081826186b996b86175967186217621617576217632769296b8862198408273807387a1847161a592a381939173a653635292a0a9409783a2735273217387a197314031327084938193a983a07391436372a3715371437170313270 box27686_28_gram1646_run0_eq (box27686_28_gram1646_run32_eq)

def box27686_28_gram1646 : Tree 12 := .close 50 0x60828072607276816081826186b996b86175967186217621617576217632769296b8862198408273807387a1847161a592a381939173a653635292a0a9409783a2735273217387a197314031327084938193a983a07391436372a3715371437170313270
private theorem box27686_28_gram1646_checked : box27686_28_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1645_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1646_run (by decide +kernel)

private def box27686_28_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1645_right.bind (run row27686Orientation.signs 13 0x81939173978387a1327081932173914363725371437170313270))).map Grid.toRows)
private def box27686_28_gram1647_run0 : Option (Grid 12) := box27686_28_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1647_run0_eq : (box27686_28_gram1645_right.bind (run row27686Orientation.signs 13 0x81939173978387a1327081932173914363725371437170313270)) = box27686_28_gram1647_run0 := by decide +kernel

private theorem box27686_28_gram1647_run : box27686_28_gram1645_right.bind (run row27686Orientation.signs 13 0x81939173978387a1327081932173914363725371437170313270) = box27686_28_gram1647_run0 :=
  box27686_28_gram1647_run0_eq

private def box27686_28_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1647_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1647_left : Option (Grid 12) := box27686_28_gram1647_leftRows.map Grid.ofRows
private theorem box27686_28_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1647_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1647_left := by decide +kernel

private def box27686_28_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1647_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1647_right : Option (Grid 12) := box27686_28_gram1647_rightRows.map Grid.ofRows
private theorem box27686_28_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1647_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1647_right := by decide +kernel

private def box27686_28_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1647_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a19671973186217621984061a584938193827391738073a6537653635253719031403143a791749783527387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram1648_run0 : Option (Grid 12) := box27686_28_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1648_run0_eq : (box27686_28_gram1647_left.bind (run row27686Orientation.signs 32 0x826186b996b86175827387a19671973186217621984061a584938193827391738073a6537653635253719031403143a791749783527387a175a184a182a1a471a371)) = box27686_28_gram1648_run0 := by decide +kernel

private def box27686_28_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1648_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_28_gram1648_run32 : Option (Grid 12) := box27686_28_gram1648_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1648_run32_eq : (box27686_28_gram1648_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_28_gram1648_run32 := by decide +kernel

private theorem box27686_28_gram1648_run : box27686_28_gram1647_left.bind (run row27686Orientation.signs 33 0x826186b996b86175827387a19671973186217621984061a584938193827391738073a6537653635253719031403143a791749783527387a175a184a182a1a471a371) = box27686_28_gram1648_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826186b996b86175827387a19671973186217621984061a584938193827391738073a6537653635253719031403143a791749783527387a175a184a182a1a471a371 box27686_28_gram1648_run0_eq (box27686_28_gram1648_run32_eq)

def box27686_28_gram1648 : Tree 12 := .close 33 0x826186b996b86175827387a19671973186217621984061a584938193827391738073a6537653635253719031403143a791749783527387a175a184a182a1a471a371
private theorem box27686_28_gram1648_checked : box27686_28_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1647_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1648_run (by decide +kernel)

private def box27686_28_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1647_right.bind (run row27686Orientation.signs 32 0x98b69671973186217621984086b996b861759174978387a196718471973186217621984061a58493819382738073a65376539143635284a15371403143a7527387a175a1a371))).map Grid.toRows)
private def box27686_28_gram1649_run0 : Option (Grid 12) := box27686_28_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1649_run0_eq : (box27686_28_gram1647_right.bind (run row27686Orientation.signs 32 0x98b69671973186217621984086b996b861759174978387a196718471973186217621984061a58493819382738073a65376539143635284a15371403143a7527387a175a1a371)) = box27686_28_gram1649_run0 := by decide +kernel

private def box27686_28_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1649_run0.bind (run row27686Orientation.signs 3 0x98b696719731))).map Grid.toRows)
private def box27686_28_gram1649_run32 : Option (Grid 12) := box27686_28_gram1649_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1649_run32_eq : (box27686_28_gram1649_run0.bind (run row27686Orientation.signs 3 0x98b696719731)) = box27686_28_gram1649_run32 := by decide +kernel

private theorem box27686_28_gram1649_run : box27686_28_gram1647_right.bind (run row27686Orientation.signs 35 0x98b69671973186217621984086b996b861759174978387a196718471973186217621984061a58493819382738073a65376539143635284a15371403143a7527387a175a1a371) = box27686_28_gram1649_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69671973186217621984086b996b861759174978387a196718471973186217621984061a58493819382738073a65376539143635284a15371403143a7527387a175a1a371 box27686_28_gram1649_run0_eq (box27686_28_gram1649_run32_eq)

def box27686_28_gram1649 : Tree 12 := .close 35 0x98b69671973186217621984086b996b861759174978387a196718471973186217621984061a58493819382738073a65376539143635284a15371403143a7527387a175a1a371
private theorem box27686_28_gram1649_checked : box27686_28_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1647_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1649_run (by decide +kernel)

def box27686_28_gram1647 : Tree 12 := .split 13 0x81939173978387a1327081932173914363725371437170313270 1 10 (113325084851051) box27686_28_gram1648 box27686_28_gram1649
private theorem box27686_28_gram1647_checked : box27686_28_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1645_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1647_run box27686_28_gram1647_left_eq box27686_28_gram1647_right_eq box27686_28_gram1648_checked box27686_28_gram1649_checked

def box27686_28_gram1645 : Tree 12 := .split 25 0x765363729843847184a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a371637143717031 3 7 (73883828969325) box27686_28_gram1646 box27686_28_gram1647
private theorem box27686_28_gram1645_checked : box27686_28_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1643_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1645_run box27686_28_gram1645_left_eq box27686_28_gram1645_right_eq box27686_28_gram1646_checked box27686_28_gram1647_checked

def box27686_28_gram1643 : Tree 12 := .split 0 0x0 1 7 (-62104447762052) box27686_28_gram1644 box27686_28_gram1645
private theorem box27686_28_gram1643_checked : box27686_28_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1639_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1643_run box27686_28_gram1643_left_eq box27686_28_gram1643_right_eq box27686_28_gram1644_checked box27686_28_gram1645_checked

def box27686_28_gram1639 : Tree 12 := .split 8 0x403192304371327043a75073a3717031 1 10 (107688636678228) box27686_28_gram1640 box27686_28_gram1643
theorem box27686_28_gram1639_checked : box27686_28_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1638_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1639_run box27686_28_gram1639_left_eq box27686_28_gram1639_right_eq box27686_28_gram1640_checked box27686_28_gram1643_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
