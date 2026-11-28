module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram54_left.bind (run row27919Orientation.signs 3 0x615285718173))).map Grid.toRows)
private def box27919_12_gram55_run0 : Option (Grid 12) := box27919_12_gram55_run0Rows.map Grid.ofRows
private theorem box27919_12_gram55_run0_eq : (box27919_12_gram54_left.bind (run row27919Orientation.signs 3 0x615285718173)) = box27919_12_gram55_run0 := by decide +kernel

private theorem box27919_12_gram55_run : box27919_12_gram54_left.bind (run row27919Orientation.signs 3 0x615285718173) = box27919_12_gram55_run0 :=
  box27919_12_gram55_run0_eq

private def box27919_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram55_run0 0 0 1 7 (-104065979444149) false).map Grid.toRows)
private def box27919_12_gram55_left : Option (Grid 12) := box27919_12_gram55_leftRows.map Grid.ofRows
private theorem box27919_12_gram55_left_eq : splitChild? row27919Orientation.signs box27919_12_gram55_run0 0 0 1 7 (-104065979444149) false = box27919_12_gram55_left := by decide +kernel

private def box27919_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram55_run0 0 0 1 7 (-104065979444149) true).map Grid.toRows)
private def box27919_12_gram55_right : Option (Grid 12) := box27919_12_gram55_rightRows.map Grid.ofRows
private theorem box27919_12_gram55_right_eq : splitChild? row27919Orientation.signs box27919_12_gram55_run0 0 0 1 7 (-104065979444149) true = box27919_12_gram55_right := by decide +kernel

private def box27919_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram55_left.bind (run row27919Orientation.signs 32 0x63b9965363b996536320321063b9965350212130321063b9965365b2b28121306320321063b921303210b35260522130321096b75287b785b3758573827350739753534121303210b17581732173b781768154714371827132717031))).map Grid.toRows)
private def box27919_12_gram56_run0 : Option (Grid 12) := box27919_12_gram56_run0Rows.map Grid.ofRows
private theorem box27919_12_gram56_run0_eq : (box27919_12_gram55_left.bind (run row27919Orientation.signs 32 0x63b9965363b996536320321063b9965350212130321063b9965365b2b28121306320321063b921303210b35260522130321096b75287b785b3758573827350739753534121303210b17581732173b781768154714371827132717031)) = box27919_12_gram56_run0 := by decide +kernel

private def box27919_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram56_run0.bind (run row27919Orientation.signs 14 0x63b9965363b996536320321063b9965350212130321063b9965365b2))).map Grid.toRows)
private def box27919_12_gram56_run32 : Option (Grid 12) := box27919_12_gram56_run32Rows.map Grid.ofRows
private theorem box27919_12_gram56_run32_eq : (box27919_12_gram56_run0.bind (run row27919Orientation.signs 14 0x63b9965363b996536320321063b9965350212130321063b9965365b2)) = box27919_12_gram56_run32 := by decide +kernel

private theorem box27919_12_gram56_run : box27919_12_gram55_left.bind (run row27919Orientation.signs 46 0x63b9965363b996536320321063b9965350212130321063b9965365b2b28121306320321063b921303210b35260522130321096b75287b785b3758573827350739753534121303210b17581732173b781768154714371827132717031) = box27919_12_gram56_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x63b9965363b996536320321063b9965350212130321063b9965365b2b28121306320321063b921303210b35260522130321096b75287b785b3758573827350739753534121303210b17581732173b781768154714371827132717031 box27919_12_gram56_run0_eq (box27919_12_gram56_run32_eq)

private def box27919_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram56_run32 0 0 3 7 (54844990060064) false).map Grid.toRows)
private def box27919_12_gram56_left : Option (Grid 12) := box27919_12_gram56_leftRows.map Grid.ofRows
private theorem box27919_12_gram56_left_eq : splitChild? row27919Orientation.signs box27919_12_gram56_run32 0 0 3 7 (54844990060064) false = box27919_12_gram56_left := by decide +kernel

private def box27919_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram56_run32 0 0 3 7 (54844990060064) true).map Grid.toRows)
private def box27919_12_gram56_right : Option (Grid 12) := box27919_12_gram56_rightRows.map Grid.ofRows
private theorem box27919_12_gram56_right_eq : splitChild? row27919Orientation.signs box27919_12_gram56_run32 0 0 3 7 (54844990060064) true = box27919_12_gram56_right := by decide +kernel

private def box27919_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram56_left.bind (run row27919Orientation.signs 32 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475b375a274a1748573917390739753965365b2b352a791b481b281847142515341403163b95287b785b375a1948573827391738173807397539653945343717031))).map Grid.toRows)
private def box27919_12_gram57_run0 : Option (Grid 12) := box27919_12_gram57_run0Rows.map Grid.ofRows
private theorem box27919_12_gram57_run0_eq : (box27919_12_gram56_left.bind (run row27919Orientation.signs 32 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475b375a274a1748573917390739753965365b2b352a791b481b281847142515341403163b95287b785b375a1948573827391738173807397539653945343717031)) = box27919_12_gram57_run0 := by decide +kernel

private def box27919_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram57_run0.bind (run row27919Orientation.signs 32 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475))).map Grid.toRows)
private def box27919_12_gram57_run32 : Option (Grid 12) := box27919_12_gram57_run32Rows.map Grid.ofRows
private theorem box27919_12_gram57_run32_eq : (box27919_12_gram57_run0.bind (run row27919Orientation.signs 32 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475)) = box27919_12_gram57_run32 := by decide +kernel

private def box27919_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram57_run32.bind (run row27919Orientation.signs 19 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073))).map Grid.toRows)
private def box27919_12_gram57_run64 : Option (Grid 12) := box27919_12_gram57_run64Rows.map Grid.ofRows
private theorem box27919_12_gram57_run64_eq : (box27919_12_gram57_run32.bind (run row27919Orientation.signs 19 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073)) = box27919_12_gram57_run64 := by decide +kernel

private theorem box27919_12_gram57_run : box27919_12_gram56_left.bind (run row27919Orientation.signs 83 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475b375a274a1748573917390739753965365b2b352a791b481b281847142515341403163b95287b785b375a1948573827391738173807397539653945343717031) = box27919_12_gram57_run64 :=
  run_from_eq row27919Orientation.signs 32 51 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475b375a274a1748573917390739753965365b2b352a791b481b281847142515341403163b95287b785b375a1948573827391738173807397539653945343717031 box27919_12_gram57_run0_eq (run_from_eq row27919Orientation.signs 32 19 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475 box27919_12_gram57_run32_eq (box27919_12_gram57_run64_eq))

def box27919_12_gram57 : Tree 12 := .close 83 0xa65365b2a592a35295323271a521b2902130632063a592a532a5a395a574a174a793a5936073a3527632a590a74063b9a3959673a543a0627632a391a091632063b9a295a095b375b084a574a17496736073925365b263527632a791a04163b95287b785b475b375a274a1748573917390739753965365b2b352a791b481b281847142515341403163b95287b785b375a1948573827391738173807397539653945343717031
private theorem box27919_12_gram57_checked : box27919_12_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram57_run (by decide +kernel)

private def box27919_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram56_right.bind (run row27919Orientation.signs 32 0x321063b99673763221306320321063b99653925365b2b2812130632063b9a574965365b2b3526052a79163b95287a1948573827391738173507397539453b352437132717031))).map Grid.toRows)
private def box27919_12_gram58_run0 : Option (Grid 12) := box27919_12_gram58_run0Rows.map Grid.ofRows
private theorem box27919_12_gram58_run0_eq : (box27919_12_gram56_right.bind (run row27919Orientation.signs 32 0x321063b99673763221306320321063b99653925365b2b2812130632063b9a574965365b2b3526052a79163b95287a1948573827391738173507397539453b352437132717031)) = box27919_12_gram58_run0 := by decide +kernel

private def box27919_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram58_run0.bind (run row27919Orientation.signs 3 0x321063b99673))).map Grid.toRows)
private def box27919_12_gram58_run32 : Option (Grid 12) := box27919_12_gram58_run32Rows.map Grid.ofRows
private theorem box27919_12_gram58_run32_eq : (box27919_12_gram58_run0.bind (run row27919Orientation.signs 3 0x321063b99673)) = box27919_12_gram58_run32 := by decide +kernel

private theorem box27919_12_gram58_run : box27919_12_gram56_right.bind (run row27919Orientation.signs 35 0x321063b99673763221306320321063b99653925365b2b2812130632063b9a574965365b2b3526052a79163b95287a1948573827391738173507397539453b352437132717031) = box27919_12_gram58_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x321063b99673763221306320321063b99653925365b2b2812130632063b9a574965365b2b3526052a79163b95287a1948573827391738173507397539453b352437132717031 box27919_12_gram58_run0_eq (box27919_12_gram58_run32_eq)

private def box27919_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram58_run32 0 0 1 7 (-109600109298413) false).map Grid.toRows)
private def box27919_12_gram58_left : Option (Grid 12) := box27919_12_gram58_leftRows.map Grid.ofRows
private theorem box27919_12_gram58_left_eq : splitChild? row27919Orientation.signs box27919_12_gram58_run32 0 0 1 7 (-109600109298413) false = box27919_12_gram58_left := by decide +kernel

private def box27919_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram58_run32 0 0 1 7 (-109600109298413) true).map Grid.toRows)
private def box27919_12_gram58_right : Option (Grid 12) := box27919_12_gram58_rightRows.map Grid.ofRows
private theorem box27919_12_gram58_right_eq : splitChild? row27919Orientation.signs box27919_12_gram58_run32 0 0 1 7 (-109600109298413) true = box27919_12_gram58_right := by decide +kernel

private def box27919_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram58_left.bind (run row27919Orientation.signs 19 0x94a0a095907397539453a543a562a06253414031a29560739253a54376325471437132717031))).map Grid.toRows)
private def box27919_12_gram59_run0 : Option (Grid 12) := box27919_12_gram59_run0Rows.map Grid.ofRows
private theorem box27919_12_gram59_run0_eq : (box27919_12_gram58_left.bind (run row27919Orientation.signs 19 0x94a0a095907397539453a543a562a06253414031a29560739253a54376325471437132717031)) = box27919_12_gram59_run0 := by decide +kernel

private theorem box27919_12_gram59_run : box27919_12_gram58_left.bind (run row27919Orientation.signs 19 0x94a0a095907397539453a543a562a06253414031a29560739253a54376325471437132717031) = box27919_12_gram59_run0 :=
  box27919_12_gram59_run0_eq

def box27919_12_gram59 : Tree 12 := .close 19 0x94a0a095907397539453a543a562a06253414031a29560739253a54376325471437132717031
private theorem box27919_12_gram59_checked : box27919_12_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram59_run (by decide +kernel)

private def box27919_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram58_right.bind (run row27919Orientation.signs 21 0xa593a543a352a5905287a3958573a543a06253413270a395a295a394907360739453a543547143717031))).map Grid.toRows)
private def box27919_12_gram60_run0 : Option (Grid 12) := box27919_12_gram60_run0Rows.map Grid.ofRows
private theorem box27919_12_gram60_run0_eq : (box27919_12_gram58_right.bind (run row27919Orientation.signs 21 0xa593a543a352a5905287a3958573a543a06253413270a395a295a394907360739453a543547143717031)) = box27919_12_gram60_run0 := by decide +kernel

private theorem box27919_12_gram60_run : box27919_12_gram58_right.bind (run row27919Orientation.signs 21 0xa593a543a352a5905287a3958573a543a06253413270a395a295a394907360739453a543547143717031) = box27919_12_gram60_run0 :=
  box27919_12_gram60_run0_eq

def box27919_12_gram60 : Tree 12 := .close 21 0xa593a543a352a5905287a3958573a543a06253413270a395a295a394907360739453a543547143717031
private theorem box27919_12_gram60_checked : box27919_12_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram60_run (by decide +kernel)

def box27919_12_gram58 : Tree 12 := .split 35 0x321063b99673763221306320321063b99653925365b2b2812130632063b9a574965365b2b3526052a79163b95287a1948573827391738173507397539453b352437132717031 1 7 (-109600109298413) box27919_12_gram59 box27919_12_gram60
private theorem box27919_12_gram58_checked : box27919_12_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram58_run box27919_12_gram58_left_eq box27919_12_gram58_right_eq box27919_12_gram59_checked box27919_12_gram60_checked

def box27919_12_gram56 : Tree 12 := .split 46 0x63b9965363b996536320321063b9965350212130321063b9965365b2b28121306320321063b921303210b35260522130321096b75287b785b3758573827350739753534121303210b17581732173b781768154714371827132717031 3 7 (54844990060064) box27919_12_gram57 box27919_12_gram58
private theorem box27919_12_gram56_checked : box27919_12_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram56_run box27919_12_gram56_left_eq box27919_12_gram56_right_eq box27919_12_gram57_checked box27919_12_gram58_checked

private def box27919_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram55_right.bind (run row27919Orientation.signs 4 0x5341985354714371))).map Grid.toRows)
private def box27919_12_gram61_run0 : Option (Grid 12) := box27919_12_gram61_run0Rows.map Grid.ofRows
private theorem box27919_12_gram61_run0_eq : (box27919_12_gram55_right.bind (run row27919Orientation.signs 4 0x5341985354714371)) = box27919_12_gram61_run0 := by decide +kernel

private theorem box27919_12_gram61_run : box27919_12_gram55_right.bind (run row27919Orientation.signs 4 0x5341985354714371) = box27919_12_gram61_run0 :=
  box27919_12_gram61_run0_eq

private def box27919_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram61_run0 0 0 3 7 (54844990060064) false).map Grid.toRows)
private def box27919_12_gram61_left : Option (Grid 12) := box27919_12_gram61_leftRows.map Grid.ofRows
private theorem box27919_12_gram61_left_eq : splitChild? row27919Orientation.signs box27919_12_gram61_run0 0 0 3 7 (54844990060064) false = box27919_12_gram61_left := by decide +kernel

private def box27919_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram61_run0 0 0 3 7 (54844990060064) true).map Grid.toRows)
private def box27919_12_gram61_right : Option (Grid 12) := box27919_12_gram61_rightRows.map Grid.ofRows
private theorem box27919_12_gram61_right_eq : splitChild? row27919Orientation.signs box27919_12_gram61_run0 0 0 3 7 (54844990060064) true = box27919_12_gram61_right := by decide +kernel

private def box27919_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram61_left.bind (run row27919Orientation.signs 32 0xa592a251a521213092a532a5a395a574a174a793a593a753a253a543a352a395a574a593a352a791a574a174a2539253a352a7915287a574a174857382739753a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_12_gram62_run0 : Option (Grid 12) := box27919_12_gram62_run0Rows.map Grid.ofRows
private theorem box27919_12_gram62_run0_eq : (box27919_12_gram61_left.bind (run row27919Orientation.signs 32 0xa592a251a521213092a532a5a395a574a174a793a593a753a253a543a352a395a574a593a352a791a574a174a2539253a352a7915287a574a174857382739753a79153413270a19491739753945343717031)) = box27919_12_gram62_run0 := by decide +kernel

private def box27919_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram62_run0.bind (run row27919Orientation.signs 9 0xa592a251a521213092a532a5a395a574a174))).map Grid.toRows)
private def box27919_12_gram62_run32 : Option (Grid 12) := box27919_12_gram62_run32Rows.map Grid.ofRows
private theorem box27919_12_gram62_run32_eq : (box27919_12_gram62_run0.bind (run row27919Orientation.signs 9 0xa592a251a521213092a532a5a395a574a174)) = box27919_12_gram62_run32 := by decide +kernel

private theorem box27919_12_gram62_run : box27919_12_gram61_left.bind (run row27919Orientation.signs 41 0xa592a251a521213092a532a5a395a574a174a793a593a753a253a543a352a395a574a593a352a791a574a174a2539253a352a7915287a574a174857382739753a79153413270a19491739753945343717031) = box27919_12_gram62_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0xa592a251a521213092a532a5a395a574a174a793a593a753a253a543a352a395a574a593a352a791a574a174a2539253a352a7915287a574a174857382739753a79153413270a19491739753945343717031 box27919_12_gram62_run0_eq (box27919_12_gram62_run32_eq)

def box27919_12_gram62 : Tree 12 := .close 41 0xa592a251a521213092a532a5a395a574a174a793a593a753a253a543a352a395a574a593a352a791a574a174a2539253a352a7915287a574a174857382739753a79153413270a19491739753945343717031
private theorem box27919_12_gram62_checked : box27919_12_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram62_run (by decide +kernel)

private def box27919_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram61_right.bind (run row27919Orientation.signs 32 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574a593a352a791a391a574a174a791a174a791a174a791a174a791a1749253a7915287a19461848573827391739073507397539453534140313270817343717031))).map Grid.toRows)
private def box27919_12_gram63_run0 : Option (Grid 12) := box27919_12_gram63_run0Rows.map Grid.ofRows
private theorem box27919_12_gram63_run0_eq : (box27919_12_gram61_right.bind (run row27919Orientation.signs 32 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574a593a352a791a391a574a174a791a174a791a174a791a174a791a1749253a7915287a19461848573827391739073507397539453534140313270817343717031)) = box27919_12_gram63_run0 := by decide +kernel

private def box27919_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram63_run0.bind (run row27919Orientation.signs 32 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574))).map Grid.toRows)
private def box27919_12_gram63_run32 : Option (Grid 12) := box27919_12_gram63_run32Rows.map Grid.ofRows
private theorem box27919_12_gram63_run32_eq : (box27919_12_gram63_run0.bind (run row27919Orientation.signs 32 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574)) = box27919_12_gram63_run32 := by decide +kernel

private def box27919_12_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram63_run32.bind (run row27919Orientation.signs 2 0x30a5a395))).map Grid.toRows)
private def box27919_12_gram63_run64 : Option (Grid 12) := box27919_12_gram63_run64Rows.map Grid.ofRows
private theorem box27919_12_gram63_run64_eq : (box27919_12_gram63_run32.bind (run row27919Orientation.signs 2 0x30a5a395)) = box27919_12_gram63_run64 := by decide +kernel

private theorem box27919_12_gram63_run : box27919_12_gram61_right.bind (run row27919Orientation.signs 66 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574a593a352a791a391a574a174a791a174a791a174a791a174a791a1749253a7915287a19461848573827391739073507397539453534140313270817343717031) = box27919_12_gram63_run64 :=
  run_from_eq row27919Orientation.signs 32 34 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574a593a352a791a391a574a174a791a174a791a174a791a174a791a1749253a7915287a19461848573827391739073507397539453534140313270817343717031 box27919_12_gram63_run0_eq (run_from_eq row27919Orientation.signs 32 2 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574 box27919_12_gram63_run32_eq (box27919_12_gram63_run64_eq))

def box27919_12_gram63 : Tree 12 := .close 66 0x30a5a39550a4a574a074a793a593a062a352a72160212130972061a892a532a5a395a174a893a793a593a753a253a543a852a352a395a593a853a253a543a352a395a574a593a352a791a391a574a174a791a174a791a174a791a174a791a1749253a7915287a19461848573827391739073507397539453534140313270817343717031
private theorem box27919_12_gram63_checked : box27919_12_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram63_run (by decide +kernel)

def box27919_12_gram61 : Tree 12 := .split 4 0x5341985354714371 3 7 (54844990060064) box27919_12_gram62 box27919_12_gram63
private theorem box27919_12_gram61_checked : box27919_12_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram61_run box27919_12_gram61_left_eq box27919_12_gram61_right_eq box27919_12_gram62_checked box27919_12_gram63_checked

def box27919_12_gram55 : Tree 12 := .split 3 0x615285718173 1 7 (-104065979444149) box27919_12_gram56 box27919_12_gram61
theorem box27919_12_gram55_checked : box27919_12_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram55_run box27919_12_gram55_left_eq box27919_12_gram55_right_eq box27919_12_gram56_checked box27919_12_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
