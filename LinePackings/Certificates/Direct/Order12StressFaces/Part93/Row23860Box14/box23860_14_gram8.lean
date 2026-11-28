module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds

/-! # Gram checks for row 23860 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram7_left.bind (run row23860Orientation.signs 4 0x4321425354b14251))).map Grid.toRows)
private def box23860_14_gram8_run0 : Option (Grid 12) := box23860_14_gram8_run0Rows.map Grid.ofRows
private theorem box23860_14_gram8_run0_eq : (box23860_14_gram7_left.bind (run row23860Orientation.signs 4 0x4321425354b14251)) = box23860_14_gram8_run0 := by decide +kernel

private theorem box23860_14_gram8_run : box23860_14_gram7_left.bind (run row23860Orientation.signs 4 0x4321425354b14251) = box23860_14_gram8_run0 :=
  box23860_14_gram8_run0_eq

private def box23860_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram8_run0 0 0 0 5 (186007432649512) false).map Grid.toRows)
private def box23860_14_gram8_left : Option (Grid 12) := box23860_14_gram8_leftRows.map Grid.ofRows
private theorem box23860_14_gram8_left_eq : splitChild? row23860Orientation.signs box23860_14_gram8_run0 0 0 0 5 (186007432649512) false = box23860_14_gram8_left := by decide +kernel

private def box23860_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram8_run0 0 0 0 5 (186007432649512) true).map Grid.toRows)
private def box23860_14_gram8_right : Option (Grid 12) := box23860_14_gram8_rightRows.map Grid.ofRows
private theorem box23860_14_gram8_right_eq : splitChild? row23860Orientation.signs box23860_14_gram8_run0 0 0 0 5 (186007432649512) true = box23860_14_gram8_right := by decide +kernel

private def box23860_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram8_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_14_gram9_run0 : Option (Grid 12) := box23860_14_gram9_run0Rows.map Grid.ofRows
private theorem box23860_14_gram9_run0_eq : (box23860_14_gram8_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_14_gram9_run0 := by decide +kernel

private theorem box23860_14_gram9_run : box23860_14_gram8_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_14_gram9_run0 :=
  box23860_14_gram9_run0_eq

private def box23860_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram9_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box23860_14_gram9_left : Option (Grid 12) := box23860_14_gram9_leftRows.map Grid.ofRows
private theorem box23860_14_gram9_left_eq : splitChild? row23860Orientation.signs box23860_14_gram9_run0 0 0 1 11 (79087867400195) false = box23860_14_gram9_left := by decide +kernel

private def box23860_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram9_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box23860_14_gram9_right : Option (Grid 12) := box23860_14_gram9_rightRows.map Grid.ofRows
private theorem box23860_14_gram9_right_eq : splitChild? row23860Orientation.signs box23860_14_gram9_run0 0 0 1 11 (79087867400195) true = box23860_14_gram9_right := by decide +kernel

private def box23860_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram9_left.bind (run row23860Orientation.signs 17 0x738575327385753273857532324042536052654032404310738542534351405154b1))).map Grid.toRows)
private def box23860_14_gram10_run0 : Option (Grid 12) := box23860_14_gram10_run0Rows.map Grid.ofRows
private theorem box23860_14_gram10_run0_eq : (box23860_14_gram9_left.bind (run row23860Orientation.signs 17 0x738575327385753273857532324042536052654032404310738542534351405154b1)) = box23860_14_gram10_run0 := by decide +kernel

private theorem box23860_14_gram10_run : box23860_14_gram9_left.bind (run row23860Orientation.signs 17 0x738575327385753273857532324042536052654032404310738542534351405154b1) = box23860_14_gram10_run0 :=
  box23860_14_gram10_run0_eq

private def box23860_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram10_run0 0 0 0 5 (175731822754014) false).map Grid.toRows)
private def box23860_14_gram10_left : Option (Grid 12) := box23860_14_gram10_leftRows.map Grid.ofRows
private theorem box23860_14_gram10_left_eq : splitChild? row23860Orientation.signs box23860_14_gram10_run0 0 0 0 5 (175731822754014) false = box23860_14_gram10_left := by decide +kernel

private def box23860_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram10_run0 0 0 0 5 (175731822754014) true).map Grid.toRows)
private def box23860_14_gram10_right : Option (Grid 12) := box23860_14_gram10_rightRows.map Grid.ofRows
private theorem box23860_14_gram10_right_eq : splitChild? row23860Orientation.signs box23860_14_gram10_run0 0 0 0 5 (175731822754014) true = box23860_14_gram10_right := by decide +kernel

private def box23860_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram10_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537532743274a994a7738597a497534253954375324321946021307420321074a9738597a497534253954375327432432194b064b0b960946021307420321073854253705360527532b0514051215095305310))).map Grid.toRows)
private def box23860_14_gram11_run0 : Option (Grid 12) := box23860_14_gram11_run0Rows.map Grid.ofRows
private theorem box23860_14_gram11_run0_eq : (box23860_14_gram10_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537532743274a994a7738597a497534253954375324321946021307420321074a9738597a497534253954375327432432194b064b0b960946021307420321073854253705360527532b0514051215095305310)) = box23860_14_gram11_run0 := by decide +kernel

private def box23860_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram11_run0.bind (run row23860Orientation.signs 13 0x74a994a797a497537532743274a994a7738597a4975342539543))).map Grid.toRows)
private def box23860_14_gram11_run32 : Option (Grid 12) := box23860_14_gram11_run32Rows.map Grid.ofRows
private theorem box23860_14_gram11_run32_eq : (box23860_14_gram11_run0.bind (run row23860Orientation.signs 13 0x74a994a797a497537532743274a994a7738597a4975342539543)) = box23860_14_gram11_run32 := by decide +kernel

private theorem box23860_14_gram11_run : box23860_14_gram10_left.bind (run row23860Orientation.signs 45 0x74a994a797a497537532743274a994a7738597a497534253954375324321946021307420321074a9738597a497534253954375327432432194b064b0b960946021307420321073854253705360527532b0514051215095305310) = box23860_14_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x74a994a797a497537532743274a994a7738597a497534253954375324321946021307420321074a9738597a497534253954375327432432194b064b0b960946021307420321073854253705360527532b0514051215095305310 box23860_14_gram11_run0_eq (box23860_14_gram11_run32_eq)

def box23860_14_gram11 : Tree 12 := .close 45 0x74a994a797a497537532743274a994a7738597a497534253954375324321946021307420321074a9738597a497534253954375327432432194b064b0b960946021307420321073854253705360527532b0514051215095305310
private theorem box23860_14_gram11_checked : box23860_14_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram11_run (by decide +kernel)

private def box23860_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram10_right.bind (run row23860Orientation.signs 32 0x4397739597a474a994a797a4975374a994a7738597a49753753274a994a7738597a497537532742074a9738597a4975342537053954375327432953194b091b0b9603240742073854253705375324351b051405195305310))).map Grid.toRows)
private def box23860_14_gram12_run0 : Option (Grid 12) := box23860_14_gram12_run0Rows.map Grid.ofRows
private theorem box23860_14_gram12_run0_eq : (box23860_14_gram10_right.bind (run row23860Orientation.signs 32 0x4397739597a474a994a797a4975374a994a7738597a49753753274a994a7738597a497537532742074a9738597a4975342537053954375327432953194b091b0b9603240742073854253705375324351b051405195305310)) = box23860_14_gram12_run0 := by decide +kernel

private def box23860_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram12_run0.bind (run row23860Orientation.signs 12 0x4397739597a474a994a797a4975374a994a7738597a49753))).map Grid.toRows)
private def box23860_14_gram12_run32 : Option (Grid 12) := box23860_14_gram12_run32Rows.map Grid.ofRows
private theorem box23860_14_gram12_run32_eq : (box23860_14_gram12_run0.bind (run row23860Orientation.signs 12 0x4397739597a474a994a797a4975374a994a7738597a49753)) = box23860_14_gram12_run32 := by decide +kernel

private theorem box23860_14_gram12_run : box23860_14_gram10_right.bind (run row23860Orientation.signs 44 0x4397739597a474a994a797a4975374a994a7738597a49753753274a994a7738597a497537532742074a9738597a4975342537053954375327432953194b091b0b9603240742073854253705375324351b051405195305310) = box23860_14_gram12_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x4397739597a474a994a797a4975374a994a7738597a49753753274a994a7738597a497537532742074a9738597a4975342537053954375327432953194b091b0b9603240742073854253705375324351b051405195305310 box23860_14_gram12_run0_eq (box23860_14_gram12_run32_eq)

def box23860_14_gram12 : Tree 12 := .close 44 0x4397739597a474a994a797a4975374a994a7738597a49753753274a994a7738597a497537532742074a9738597a4975342537053954375327432953194b091b0b9603240742073854253705375324351b051405195305310
private theorem box23860_14_gram12_checked : box23860_14_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram12_run (by decide +kernel)

def box23860_14_gram10 : Tree 12 := .split 17 0x738575327385753273857532324042536052654032404310738542534351405154b1 0 5 (175731822754014) box23860_14_gram11 box23860_14_gram12
private theorem box23860_14_gram10_checked : box23860_14_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram10_run box23860_14_gram10_left_eq box23860_14_gram10_right_eq box23860_14_gram11_checked box23860_14_gram12_checked

private def box23860_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram9_right.bind (run row23860Orientation.signs 18 0x738575327385753232402130738542537532324061b542536052435140516540738554b1))).map Grid.toRows)
private def box23860_14_gram13_run0 : Option (Grid 12) := box23860_14_gram13_run0Rows.map Grid.ofRows
private theorem box23860_14_gram13_run0_eq : (box23860_14_gram9_right.bind (run row23860Orientation.signs 18 0x738575327385753232402130738542537532324061b542536052435140516540738554b1)) = box23860_14_gram13_run0 := by decide +kernel

private theorem box23860_14_gram13_run : box23860_14_gram9_right.bind (run row23860Orientation.signs 18 0x738575327385753232402130738542537532324061b542536052435140516540738554b1) = box23860_14_gram13_run0 :=
  box23860_14_gram13_run0_eq

private def box23860_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram13_run0 0 0 0 5 (175731822754014) false).map Grid.toRows)
private def box23860_14_gram13_left : Option (Grid 12) := box23860_14_gram13_leftRows.map Grid.ofRows
private theorem box23860_14_gram13_left_eq : splitChild? row23860Orientation.signs box23860_14_gram13_run0 0 0 0 5 (175731822754014) false = box23860_14_gram13_left := by decide +kernel

private def box23860_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram13_run0 0 0 0 5 (175731822754014) true).map Grid.toRows)
private def box23860_14_gram13_right : Option (Grid 12) := box23860_14_gram13_rightRows.map Grid.ofRows
private theorem box23860_14_gram13_right_eq : splitChild? row23860Orientation.signs box23860_14_gram13_run0 0 0 0 5 (175731822754014) true = box23860_14_gram13_right := by decide +kernel

private def box23860_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram13_left.bind (run row23860Orientation.signs 32 0x539795767395738597a4764285b17621954021307420321074a994a797a497534253753271329460213074207120321095b67385425381537053753285b164b061b0b9602130321073858153605275324351b051405132502150654095305310))).map Grid.toRows)
private def box23860_14_gram14_run0 : Option (Grid 12) := box23860_14_gram14_run0Rows.map Grid.ofRows
private theorem box23860_14_gram14_run0_eq : (box23860_14_gram13_left.bind (run row23860Orientation.signs 32 0x539795767395738597a4764285b17621954021307420321074a994a797a497534253753271329460213074207120321095b67385425381537053753285b164b061b0b9602130321073858153605275324351b051405132502150654095305310)) = box23860_14_gram14_run0 := by decide +kernel

private def box23860_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram14_run0.bind (run row23860Orientation.signs 16 0x539795767395738597a4764285b17621954021307420321074a994a797a49753))).map Grid.toRows)
private def box23860_14_gram14_run32 : Option (Grid 12) := box23860_14_gram14_run32Rows.map Grid.ofRows
private theorem box23860_14_gram14_run32_eq : (box23860_14_gram14_run0.bind (run row23860Orientation.signs 16 0x539795767395738597a4764285b17621954021307420321074a994a797a49753)) = box23860_14_gram14_run32 := by decide +kernel

private theorem box23860_14_gram14_run : box23860_14_gram13_left.bind (run row23860Orientation.signs 48 0x539795767395738597a4764285b17621954021307420321074a994a797a497534253753271329460213074207120321095b67385425381537053753285b164b061b0b9602130321073858153605275324351b051405132502150654095305310) = box23860_14_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x539795767395738597a4764285b17621954021307420321074a994a797a497534253753271329460213074207120321095b67385425381537053753285b164b061b0b9602130321073858153605275324351b051405132502150654095305310 box23860_14_gram14_run0_eq (box23860_14_gram14_run32_eq)

def box23860_14_gram14 : Tree 12 := .close 48 0x539795767395738597a4764285b17621954021307420321074a994a797a497534253753271329460213074207120321095b67385425381537053753285b164b061b0b9602130321073858153605275324351b051405132502150654095305310
private theorem box23860_14_gram14_checked : box23860_14_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram14_run (by decide +kernel)

private def box23860_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram13_right.bind (run row23860Orientation.signs 28 0x73857532738597a47532742073857532738575327385705375327385753273854253753294b0b960712032104351b0514051215095305310))).map Grid.toRows)
private def box23860_14_gram15_run0 : Option (Grid 12) := box23860_14_gram15_run0Rows.map Grid.ofRows
private theorem box23860_14_gram15_run0_eq : (box23860_14_gram13_right.bind (run row23860Orientation.signs 28 0x73857532738597a47532742073857532738575327385705375327385753273854253753294b0b960712032104351b0514051215095305310)) = box23860_14_gram15_run0 := by decide +kernel

private theorem box23860_14_gram15_run : box23860_14_gram13_right.bind (run row23860Orientation.signs 28 0x73857532738597a47532742073857532738575327385705375327385753273854253753294b0b960712032104351b0514051215095305310) = box23860_14_gram15_run0 :=
  box23860_14_gram15_run0_eq

private def box23860_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram15_run0 0 0 1 11 (84881993992936) false).map Grid.toRows)
private def box23860_14_gram15_left : Option (Grid 12) := box23860_14_gram15_leftRows.map Grid.ofRows
private theorem box23860_14_gram15_left_eq : splitChild? row23860Orientation.signs box23860_14_gram15_run0 0 0 1 11 (84881993992936) false = box23860_14_gram15_left := by decide +kernel

private def box23860_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram15_run0 0 0 1 11 (84881993992936) true).map Grid.toRows)
private def box23860_14_gram15_right : Option (Grid 12) := box23860_14_gram15_rightRows.map Grid.ofRows
private theorem box23860_14_gram15_right_eq : splitChild? row23860Orientation.signs box23860_14_gram15_run0 0 0 1 11 (84881993992936) true = box23860_14_gram15_right := by decide +kernel

private def box23860_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram15_left.bind (run row23860Orientation.signs 27 0x74327340324074a994a797a4975342539543753274324351405194b0b960324074a97385975342539543753285b154b1b051953191b0))).map Grid.toRows)
private def box23860_14_gram16_run0 : Option (Grid 12) := box23860_14_gram16_run0Rows.map Grid.ofRows
private theorem box23860_14_gram16_run0_eq : (box23860_14_gram15_left.bind (run row23860Orientation.signs 27 0x74327340324074a994a797a4975342539543753274324351405194b0b960324074a97385975342539543753285b154b1b051953191b0)) = box23860_14_gram16_run0 := by decide +kernel

private theorem box23860_14_gram16_run : box23860_14_gram15_left.bind (run row23860Orientation.signs 27 0x74327340324074a994a797a4975342539543753274324351405194b0b960324074a97385975342539543753285b154b1b051953191b0) = box23860_14_gram16_run0 :=
  box23860_14_gram16_run0_eq

def box23860_14_gram16 : Tree 12 := .close 27 0x74327340324074a994a797a4975342539543753274324351405194b0b960324074a97385975342539543753285b154b1b051953191b0
private theorem box23860_14_gram16_checked : box23860_14_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram16_run (by decide +kernel)

private def box23860_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram15_right.bind (run row23860Orientation.signs 23 0x5174715474537532713274a994a7738597a497539543753274324351953194b091b0b9607385425385b154b1b051))).map Grid.toRows)
private def box23860_14_gram17_run0 : Option (Grid 12) := box23860_14_gram17_run0Rows.map Grid.ofRows
private theorem box23860_14_gram17_run0_eq : (box23860_14_gram15_right.bind (run row23860Orientation.signs 23 0x5174715474537532713274a994a7738597a497539543753274324351953194b091b0b9607385425385b154b1b051)) = box23860_14_gram17_run0 := by decide +kernel

private theorem box23860_14_gram17_run : box23860_14_gram15_right.bind (run row23860Orientation.signs 23 0x5174715474537532713274a994a7738597a497539543753274324351953194b091b0b9607385425385b154b1b051) = box23860_14_gram17_run0 :=
  box23860_14_gram17_run0_eq

def box23860_14_gram17 : Tree 12 := .close 23 0x5174715474537532713274a994a7738597a497539543753274324351953194b091b0b9607385425385b154b1b051
private theorem box23860_14_gram17_checked : box23860_14_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram17_run (by decide +kernel)

def box23860_14_gram15 : Tree 12 := .split 28 0x73857532738597a47532742073857532738575327385705375327385753273854253753294b0b960712032104351b0514051215095305310 1 11 (84881993992936) box23860_14_gram16 box23860_14_gram17
private theorem box23860_14_gram15_checked : box23860_14_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram15_run box23860_14_gram15_left_eq box23860_14_gram15_right_eq box23860_14_gram16_checked box23860_14_gram17_checked

def box23860_14_gram13 : Tree 12 := .split 18 0x738575327385753232402130738542537532324061b542536052435140516540738554b1 0 5 (175731822754014) box23860_14_gram14 box23860_14_gram15
private theorem box23860_14_gram13_checked : box23860_14_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram13_run box23860_14_gram13_left_eq box23860_14_gram13_right_eq box23860_14_gram14_checked box23860_14_gram15_checked

def box23860_14_gram9 : Tree 12 := .split 1 0x5310 1 11 (79087867400195) box23860_14_gram10 box23860_14_gram13
private theorem box23860_14_gram9_checked : box23860_14_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram9_run box23860_14_gram9_left_eq box23860_14_gram9_right_eq box23860_14_gram10_checked box23860_14_gram13_checked

private def box23860_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_14_gram18_run0 : Option (Grid 12) := box23860_14_gram18_run0Rows.map Grid.ofRows
private theorem box23860_14_gram18_run0_eq : (box23860_14_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_14_gram18_run0 := by decide +kernel

private theorem box23860_14_gram18_run : box23860_14_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_14_gram18_run0 :=
  box23860_14_gram18_run0_eq

private def box23860_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram18_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box23860_14_gram18_left : Option (Grid 12) := box23860_14_gram18_leftRows.map Grid.ofRows
private theorem box23860_14_gram18_left_eq : splitChild? row23860Orientation.signs box23860_14_gram18_run0 0 0 1 11 (79087867400195) false = box23860_14_gram18_left := by decide +kernel

private def box23860_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram18_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box23860_14_gram18_right : Option (Grid 12) := box23860_14_gram18_rightRows.map Grid.ofRows
private theorem box23860_14_gram18_right_eq : splitChild? row23860Orientation.signs box23860_14_gram18_run0 0 0 1 11 (79087867400195) true = box23860_14_gram18_right := by decide +kernel

private def box23860_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram18_left.bind (run row23860Orientation.signs 9 0x32404351405194b091b0b960425354b1b051))).map Grid.toRows)
private def box23860_14_gram19_run0 : Option (Grid 12) := box23860_14_gram19_run0Rows.map Grid.ofRows
private theorem box23860_14_gram19_run0_eq : (box23860_14_gram18_left.bind (run row23860Orientation.signs 9 0x32404351405194b091b0b960425354b1b051)) = box23860_14_gram19_run0 := by decide +kernel

private theorem box23860_14_gram19_run : box23860_14_gram18_left.bind (run row23860Orientation.signs 9 0x32404351405194b091b0b960425354b1b051) = box23860_14_gram19_run0 :=
  box23860_14_gram19_run0_eq

private def box23860_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram19_run0 0 0 0 5 (196283042545010) false).map Grid.toRows)
private def box23860_14_gram19_left : Option (Grid 12) := box23860_14_gram19_leftRows.map Grid.ofRows
private theorem box23860_14_gram19_left_eq : splitChild? row23860Orientation.signs box23860_14_gram19_run0 0 0 0 5 (196283042545010) false = box23860_14_gram19_left := by decide +kernel

private def box23860_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram19_run0 0 0 0 5 (196283042545010) true).map Grid.toRows)
private def box23860_14_gram19_right : Option (Grid 12) := box23860_14_gram19_rightRows.map Grid.ofRows
private theorem box23860_14_gram19_right_eq : splitChild? row23860Orientation.signs box23860_14_gram19_run0 0 0 0 5 (196283042545010) true = box23860_14_gram19_right := by decide +kernel

private def box23860_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram19_left.bind (run row23860Orientation.signs 30 0x7385904360427532703294b064b0b9603240738590436042753294b064b0b960738598b34253604264b0324042533240b3514351b051405195315310))).map Grid.toRows)
private def box23860_14_gram20_run0 : Option (Grid 12) := box23860_14_gram20_run0Rows.map Grid.ofRows
private theorem box23860_14_gram20_run0_eq : (box23860_14_gram19_left.bind (run row23860Orientation.signs 30 0x7385904360427532703294b064b0b9603240738590436042753294b064b0b960738598b34253604264b0324042533240b3514351b051405195315310)) = box23860_14_gram20_run0 := by decide +kernel

private theorem box23860_14_gram20_run : box23860_14_gram19_left.bind (run row23860Orientation.signs 30 0x7385904360427532703294b064b0b9603240738590436042753294b064b0b960738598b34253604264b0324042533240b3514351b051405195315310) = box23860_14_gram20_run0 :=
  box23860_14_gram20_run0_eq

private def box23860_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram20_run0 0 0 1 11 (73293740807453) false).map Grid.toRows)
private def box23860_14_gram20_left : Option (Grid 12) := box23860_14_gram20_leftRows.map Grid.ofRows
private theorem box23860_14_gram20_left_eq : splitChild? row23860Orientation.signs box23860_14_gram20_run0 0 0 1 11 (73293740807453) false = box23860_14_gram20_left := by decide +kernel

private def box23860_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram20_run0 0 0 1 11 (73293740807453) true).map Grid.toRows)
private def box23860_14_gram20_right : Option (Grid 12) := box23860_14_gram20_rightRows.map Grid.ofRows
private theorem box23860_14_gram20_right_eq : splitChild? row23860Orientation.signs box23860_14_gram20_run0 0 0 1 11 (73293740807453) true = box23860_14_gram20_right := by decide +kernel

private def box23860_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram20_left.bind (run row23860Orientation.signs 32 0x539795877395738597a497539543753298b194b0b9603240742074a994a7738597a4975394534253954390436042753274324351405194b064b0b9603240742073854253753285b154b1b051))).map Grid.toRows)
private def box23860_14_gram21_run0 : Option (Grid 12) := box23860_14_gram21_run0Rows.map Grid.ofRows
private theorem box23860_14_gram21_run0_eq : (box23860_14_gram20_left.bind (run row23860Orientation.signs 32 0x539795877395738597a497539543753298b194b0b9603240742074a994a7738597a4975394534253954390436042753274324351405194b064b0b9603240742073854253753285b154b1b051)) = box23860_14_gram21_run0 := by decide +kernel

private def box23860_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram21_run0.bind (run row23860Orientation.signs 6 0x539795877395738597a49753))).map Grid.toRows)
private def box23860_14_gram21_run32 : Option (Grid 12) := box23860_14_gram21_run32Rows.map Grid.ofRows
private theorem box23860_14_gram21_run32_eq : (box23860_14_gram21_run0.bind (run row23860Orientation.signs 6 0x539795877395738597a49753)) = box23860_14_gram21_run32 := by decide +kernel

private theorem box23860_14_gram21_run : box23860_14_gram20_left.bind (run row23860Orientation.signs 38 0x539795877395738597a497539543753298b194b0b9603240742074a994a7738597a4975394534253954390436042753274324351405194b064b0b9603240742073854253753285b154b1b051) = box23860_14_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x539795877395738597a497539543753298b194b0b9603240742074a994a7738597a4975394534253954390436042753274324351405194b064b0b9603240742073854253753285b154b1b051 box23860_14_gram21_run0_eq (box23860_14_gram21_run32_eq)

def box23860_14_gram21 : Tree 12 := .close 38 0x539795877395738597a497539543753298b194b0b9603240742074a994a7738597a4975394534253954390436042753274324351405194b064b0b9603240742073854253753285b154b1b051
private theorem box23860_14_gram21_checked : box23860_14_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram21_run (by decide +kernel)

private def box23860_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram20_right.bind (run row23860Orientation.signs 29 0x74a994a797a497539543753294b0b960742074a994a7738597a49753954390436042753274324351405194b0b96074207385425385b154b1b051))).map Grid.toRows)
private def box23860_14_gram22_run0 : Option (Grid 12) := box23860_14_gram22_run0Rows.map Grid.ofRows
private theorem box23860_14_gram22_run0_eq : (box23860_14_gram20_right.bind (run row23860Orientation.signs 29 0x74a994a797a497539543753294b0b960742074a994a7738597a49753954390436042753274324351405194b0b96074207385425385b154b1b051)) = box23860_14_gram22_run0 := by decide +kernel

private theorem box23860_14_gram22_run : box23860_14_gram20_right.bind (run row23860Orientation.signs 29 0x74a994a797a497539543753294b0b960742074a994a7738597a49753954390436042753274324351405194b0b96074207385425385b154b1b051) = box23860_14_gram22_run0 :=
  box23860_14_gram22_run0_eq

def box23860_14_gram22 : Tree 12 := .close 29 0x74a994a797a497539543753294b0b960742074a994a7738597a49753954390436042753274324351405194b0b96074207385425385b154b1b051
private theorem box23860_14_gram22_checked : box23860_14_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram22_run (by decide +kernel)

def box23860_14_gram20 : Tree 12 := .split 30 0x7385904360427532703294b064b0b9603240738590436042753294b064b0b960738598b34253604264b0324042533240b3514351b051405195315310 1 11 (73293740807453) box23860_14_gram21 box23860_14_gram22
private theorem box23860_14_gram20_checked : box23860_14_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram20_run box23860_14_gram20_left_eq box23860_14_gram20_right_eq box23860_14_gram21_checked box23860_14_gram22_checked

private def box23860_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram19_right.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39498b3425390436042a54194b064b0b960324094534253a1439043b3514351b051405195315310))).map Grid.toRows)
private def box23860_14_gram23_run0 : Option (Grid 12) := box23860_14_gram23_run0Rows.map Grid.ofRows
private theorem box23860_14_gram23_run0_eq : (box23860_14_gram19_right.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39498b3425390436042a54194b064b0b960324094534253a1439043b3514351b051405195315310)) = box23860_14_gram23_run0 := by decide +kernel

private def box23860_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram23_run0.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0))).map Grid.toRows)
private def box23860_14_gram23_run32 : Option (Grid 12) := box23860_14_gram23_run32Rows.map Grid.ofRows
private theorem box23860_14_gram23_run32_eq : (box23860_14_gram23_run0.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0)) = box23860_14_gram23_run32 := by decide +kernel

private def box23860_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram23_run32.bind (run row23860Orientation.signs 12 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8))).map Grid.toRows)
private def box23860_14_gram23_run64 : Option (Grid 12) := box23860_14_gram23_run64Rows.map Grid.ofRows
private theorem box23860_14_gram23_run64_eq : (box23860_14_gram23_run32.bind (run row23860Orientation.signs 12 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8)) = box23860_14_gram23_run64 := by decide +kernel

private theorem box23860_14_gram23_run : box23860_14_gram19_right.bind (run row23860Orientation.signs 76 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39498b3425390436042a54194b064b0b960324094534253a1439043b3514351b051405195315310) = box23860_14_gram23_run64 :=
  run_from_eq row23860Orientation.signs 32 44 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39498b3425390436042a54194b064b0b960324094534253a1439043b3514351b051405195315310 box23860_14_gram23_run0_eq (run_from_eq row23860Orientation.signs 32 12 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0 box23860_14_gram23_run32_eq (box23860_14_gram23_run64_eq))

def box23860_14_gram23 : Tree 12 := .close 76 0x403143a9a3b8a895a875a543954398b194b0ba90ba40a3b8a895a395a875a543a043a072ba90b960ba40a395a5439543a243a0439043a0726042703298b194b064b0b960a3957385ba64a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39498b3425390436042a54194b064b0b960324094534253a1439043b3514351b051405195315310
private theorem box23860_14_gram23_checked : box23860_14_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram23_run (by decide +kernel)

def box23860_14_gram19 : Tree 12 := .split 9 0x32404351405194b091b0b960425354b1b051 0 5 (196283042545010) box23860_14_gram20 box23860_14_gram23
private theorem box23860_14_gram19_checked : box23860_14_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram19_run box23860_14_gram19_left_eq box23860_14_gram19_right_eq box23860_14_gram20_checked box23860_14_gram23_checked

private def box23860_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram18_right.bind (run row23860Orientation.signs 3 0x7032405154b1))).map Grid.toRows)
private def box23860_14_gram24_run0 : Option (Grid 12) := box23860_14_gram24_run0Rows.map Grid.ofRows
private theorem box23860_14_gram24_run0_eq : (box23860_14_gram18_right.bind (run row23860Orientation.signs 3 0x7032405154b1)) = box23860_14_gram24_run0 := by decide +kernel

private theorem box23860_14_gram24_run : box23860_14_gram18_right.bind (run row23860Orientation.signs 3 0x7032405154b1) = box23860_14_gram24_run0 :=
  box23860_14_gram24_run0_eq

private def box23860_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram24_run0 0 0 0 5 (196283042545010) false).map Grid.toRows)
private def box23860_14_gram24_left : Option (Grid 12) := box23860_14_gram24_leftRows.map Grid.ofRows
private theorem box23860_14_gram24_left_eq : splitChild? row23860Orientation.signs box23860_14_gram24_run0 0 0 0 5 (196283042545010) false = box23860_14_gram24_left := by decide +kernel

private def box23860_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram24_run0 0 0 0 5 (196283042545010) true).map Grid.toRows)
private def box23860_14_gram24_right : Option (Grid 12) := box23860_14_gram24_rightRows.map Grid.ofRows
private theorem box23860_14_gram24_right_eq : splitChild? row23860Orientation.signs box23860_14_gram24_run0 0 0 0 5 (196283042545010) true = box23860_14_gram24_right := by decide +kernel

private def box23860_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram24_left.bind (run row23860Orientation.signs 9 0x324042537053738560524351405165405310))).map Grid.toRows)
private def box23860_14_gram25_run0 : Option (Grid 12) := box23860_14_gram25_run0Rows.map Grid.ofRows
private theorem box23860_14_gram25_run0_eq : (box23860_14_gram24_left.bind (run row23860Orientation.signs 9 0x324042537053738560524351405165405310)) = box23860_14_gram25_run0 := by decide +kernel

private theorem box23860_14_gram25_run : box23860_14_gram24_left.bind (run row23860Orientation.signs 9 0x324042537053738560524351405165405310) = box23860_14_gram25_run0 :=
  box23860_14_gram25_run0_eq

private def box23860_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram25_run0 0 0 1 11 (84881993992936) false).map Grid.toRows)
private def box23860_14_gram25_left : Option (Grid 12) := box23860_14_gram25_leftRows.map Grid.ofRows
private theorem box23860_14_gram25_left_eq : splitChild? row23860Orientation.signs box23860_14_gram25_run0 0 0 1 11 (84881993992936) false = box23860_14_gram25_left := by decide +kernel

private def box23860_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram25_run0 0 0 1 11 (84881993992936) true).map Grid.toRows)
private def box23860_14_gram25_right : Option (Grid 12) := box23860_14_gram25_rightRows.map Grid.ofRows
private theorem box23860_14_gram25_right_eq : splitChild? row23860Orientation.signs box23860_14_gram25_run0 0 0 1 11 (84881993992936) true = box23860_14_gram25_right := by decide +kernel

private def box23860_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram25_left.bind (run row23860Orientation.signs 32 0xb754b78373427532742074a994a7738597a4975342539543753294b0b9603240742074a9738597a497534253954390436042753243514051953194b064b091b0b96032407420b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_14_gram26_run0 : Option (Grid 12) := box23860_14_gram26_run0Rows.map Grid.ofRows
private theorem box23860_14_gram26_run0_eq : (box23860_14_gram25_left.bind (run row23860Orientation.signs 32 0xb754b78373427532742074a994a7738597a4975342539543753294b0b9603240742074a9738597a497534253954390436042753243514051953194b064b091b0b96032407420b3107385425385b154b1b051)) = box23860_14_gram26_run0 := by decide +kernel

private def box23860_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram26_run0.bind (run row23860Orientation.signs 9 0xb754b78373427532742074a994a7738597a4))).map Grid.toRows)
private def box23860_14_gram26_run32 : Option (Grid 12) := box23860_14_gram26_run32Rows.map Grid.ofRows
private theorem box23860_14_gram26_run32_eq : (box23860_14_gram26_run0.bind (run row23860Orientation.signs 9 0xb754b78373427532742074a994a7738597a4)) = box23860_14_gram26_run32 := by decide +kernel

private theorem box23860_14_gram26_run : box23860_14_gram25_left.bind (run row23860Orientation.signs 41 0xb754b78373427532742074a994a7738597a4975342539543753294b0b9603240742074a9738597a497534253954390436042753243514051953194b064b091b0b96032407420b3107385425385b154b1b051) = box23860_14_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0xb754b78373427532742074a994a7738597a4975342539543753294b0b9603240742074a9738597a497534253954390436042753243514051953194b064b091b0b96032407420b3107385425385b154b1b051 box23860_14_gram26_run0_eq (box23860_14_gram26_run32_eq)

def box23860_14_gram26 : Tree 12 := .close 41 0xb754b78373427532742074a994a7738597a4975342539543753294b0b9603240742074a9738597a497534253954390436042753243514051953194b064b091b0b96032407420b3107385425385b154b1b051
private theorem box23860_14_gram26_checked : box23860_14_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram26_run (by decide +kernel)

private def box23860_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram25_right.bind (run row23860Orientation.signs 32 0x53979587739597a4742074a994a797a497534253954394b03240742074a9738597a498b39753425395437532743243514051953194b091b0b96032407385425385b154b1b351b051))).map Grid.toRows)
private def box23860_14_gram27_run0 : Option (Grid 12) := box23860_14_gram27_run0Rows.map Grid.ofRows
private theorem box23860_14_gram27_run0_eq : (box23860_14_gram25_right.bind (run row23860Orientation.signs 32 0x53979587739597a4742074a994a797a497534253954394b03240742074a9738597a498b39753425395437532743243514051953194b091b0b96032407385425385b154b1b351b051)) = box23860_14_gram27_run0 := by decide +kernel

private def box23860_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram27_run0.bind (run row23860Orientation.signs 4 0x53979587739597a4))).map Grid.toRows)
private def box23860_14_gram27_run32 : Option (Grid 12) := box23860_14_gram27_run32Rows.map Grid.ofRows
private theorem box23860_14_gram27_run32_eq : (box23860_14_gram27_run0.bind (run row23860Orientation.signs 4 0x53979587739597a4)) = box23860_14_gram27_run32 := by decide +kernel

private theorem box23860_14_gram27_run : box23860_14_gram25_right.bind (run row23860Orientation.signs 36 0x53979587739597a4742074a994a797a497534253954394b03240742074a9738597a498b39753425395437532743243514051953194b091b0b96032407385425385b154b1b351b051) = box23860_14_gram27_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x53979587739597a4742074a994a797a497534253954394b03240742074a9738597a498b39753425395437532743243514051953194b091b0b96032407385425385b154b1b351b051 box23860_14_gram27_run0_eq (box23860_14_gram27_run32_eq)

def box23860_14_gram27 : Tree 12 := .close 36 0x53979587739597a4742074a994a797a497534253954394b03240742074a9738597a498b39753425395437532743243514051953194b091b0b96032407385425385b154b1b351b051
private theorem box23860_14_gram27_checked : box23860_14_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram27_run (by decide +kernel)

def box23860_14_gram25 : Tree 12 := .split 9 0x324042537053738560524351405165405310 1 11 (84881993992936) box23860_14_gram26 box23860_14_gram27
private theorem box23860_14_gram25_checked : box23860_14_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram25_run box23860_14_gram25_left_eq box23860_14_gram25_right_eq box23860_14_gram26_checked box23860_14_gram27_checked

private def box23860_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram24_right.bind (run row23860Orientation.signs 22 0x32404253a243a37232404253a2439043a372a541953194b091b0b960324073854253a1434351b05140515310))).map Grid.toRows)
private def box23860_14_gram28_run0 : Option (Grid 12) := box23860_14_gram28_run0Rows.map Grid.ofRows
private theorem box23860_14_gram28_run0_eq : (box23860_14_gram24_right.bind (run row23860Orientation.signs 22 0x32404253a243a37232404253a2439043a372a541953194b091b0b960324073854253a1434351b05140515310)) = box23860_14_gram28_run0 := by decide +kernel

private theorem box23860_14_gram28_run : box23860_14_gram24_right.bind (run row23860Orientation.signs 22 0x32404253a243a37232404253a2439043a372a541953194b091b0b960324073854253a1434351b05140515310) = box23860_14_gram28_run0 :=
  box23860_14_gram28_run0_eq

private def box23860_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram28_run0 0 0 1 11 (84881993992936) false).map Grid.toRows)
private def box23860_14_gram28_left : Option (Grid 12) := box23860_14_gram28_leftRows.map Grid.ofRows
private theorem box23860_14_gram28_left_eq : splitChild? row23860Orientation.signs box23860_14_gram28_run0 0 0 1 11 (84881993992936) false = box23860_14_gram28_left := by decide +kernel

private def box23860_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram28_run0 0 0 1 11 (84881993992936) true).map Grid.toRows)
private def box23860_14_gram28_right : Option (Grid 12) := box23860_14_gram28_rightRows.map Grid.ofRows
private theorem box23860_14_gram28_right_eq : splitChild? row23860Orientation.signs box23860_14_gram28_run0 0 0 1 11 (84881993992936) true = box23860_14_gram28_right := by decide +kernel

private def box23860_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram28_left.bind (run row23860Orientation.signs 32 0xb387b795739597a4b783954375437342743294b0b96074a994a797a497534253954390436042753294b064b0b9603240742074a997a4975394534253954360427532743270324351405194b064b0b96032407385425385b154b1b351b051))).map Grid.toRows)
private def box23860_14_gram29_run0 : Option (Grid 12) := box23860_14_gram29_run0Rows.map Grid.ofRows
private theorem box23860_14_gram29_run0_eq : (box23860_14_gram28_left.bind (run row23860Orientation.signs 32 0xb387b795739597a4b783954375437342743294b0b96074a994a797a497534253954390436042753294b064b0b9603240742074a997a4975394534253954360427532743270324351405194b064b0b96032407385425385b154b1b351b051)) = box23860_14_gram29_run0 := by decide +kernel

private def box23860_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram29_run0.bind (run row23860Orientation.signs 15 0xb387b795739597a4b783954375437342743294b0b96074a994a797a49753))).map Grid.toRows)
private def box23860_14_gram29_run32 : Option (Grid 12) := box23860_14_gram29_run32Rows.map Grid.ofRows
private theorem box23860_14_gram29_run32_eq : (box23860_14_gram29_run0.bind (run row23860Orientation.signs 15 0xb387b795739597a4b783954375437342743294b0b96074a994a797a49753)) = box23860_14_gram29_run32 := by decide +kernel

private theorem box23860_14_gram29_run : box23860_14_gram28_left.bind (run row23860Orientation.signs 47 0xb387b795739597a4b783954375437342743294b0b96074a994a797a497534253954390436042753294b064b0b9603240742074a997a4975394534253954360427532743270324351405194b064b0b96032407385425385b154b1b351b051) = box23860_14_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0xb387b795739597a4b783954375437342743294b0b96074a994a797a497534253954390436042753294b064b0b9603240742074a997a4975394534253954360427532743270324351405194b064b0b96032407385425385b154b1b351b051 box23860_14_gram29_run0_eq (box23860_14_gram29_run32_eq)

def box23860_14_gram29 : Tree 12 := .close 47 0xb387b795739597a4b783954375437342743294b0b96074a994a797a497534253954390436042753294b064b0b9603240742074a997a4975394534253954360427532743270324351405194b064b0b96032407385425385b154b1b351b051
private theorem box23860_14_gram29_checked : box23860_14_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram29_run (by decide +kernel)

private def box23860_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram28_right.bind (run row23860Orientation.signs 32 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b064b0b960324074a9a395978597a4a39498b394534253a5439543a143a0439043a372604274324351405194b064b0b96032407385425385b154b140b1b351b051))).map Grid.toRows)
private def box23860_14_gram30_run0 : Option (Grid 12) := box23860_14_gram30_run0Rows.map Grid.ofRows
private theorem box23860_14_gram30_run0_eq : (box23860_14_gram28_right.bind (run row23860Orientation.signs 32 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b064b0b960324074a9a395978597a4a39498b394534253a5439543a143a0439043a372604274324351405194b064b0b96032407385425385b154b140b1b351b051)) = box23860_14_gram30_run0 := by decide +kernel

private def box23860_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram30_run0.bind (run row23860Orientation.signs 32 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b0))).map Grid.toRows)
private def box23860_14_gram30_run32 : Option (Grid 12) := box23860_14_gram30_run32Rows.map Grid.ofRows
private theorem box23860_14_gram30_run32_eq : (box23860_14_gram30_run0.bind (run row23860Orientation.signs 32 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b0)) = box23860_14_gram30_run32 := by decide +kernel

private def box23860_14_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram30_run32.bind (run row23860Orientation.signs 1 0x4310))).map Grid.toRows)
private def box23860_14_gram30_run64 : Option (Grid 12) := box23860_14_gram30_run64Rows.map Grid.ofRows
private theorem box23860_14_gram30_run64_eq : (box23860_14_gram30_run32.bind (run row23860Orientation.signs 1 0x4310)) = box23860_14_gram30_run64 := by decide +kernel

private theorem box23860_14_gram30_run : box23860_14_gram28_right.bind (run row23860Orientation.signs 65 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b064b0b960324074a9a395978597a4a39498b394534253a5439543a143a0439043a372604274324351405194b064b0b96032407385425385b154b140b1b351b051) = box23860_14_gram30_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b064b0b960324074a9a395978597a4a39498b394534253a5439543a143a0439043a372604274324351405194b064b0b96032407385425385b154b140b1b351b051 box23860_14_gram30_run0_eq (run_from_eq row23860Orientation.signs 32 1 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b0 box23860_14_gram30_run32_eq (box23860_14_gram30_run64_eq))

def box23860_14_gram30 : Tree 12 := .close 65 0x431040b943a9a3b894a7a8959785a87597a498b3a54395439043743294b0b960ba40324074a994a7a395978597a4a05498b34253a5439543904360427432ba4194b064b0b960324074a9a395978597a4a39498b394534253a5439543a143a0439043a372604274324351405194b064b0b96032407385425385b154b140b1b351b051
private theorem box23860_14_gram30_checked : box23860_14_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram30_run (by decide +kernel)

def box23860_14_gram28 : Tree 12 := .split 22 0x32404253a243a37232404253a2439043a372a541953194b091b0b960324073854253a1434351b05140515310 1 11 (84881993992936) box23860_14_gram29 box23860_14_gram30
private theorem box23860_14_gram28_checked : box23860_14_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram28_run box23860_14_gram28_left_eq box23860_14_gram28_right_eq box23860_14_gram29_checked box23860_14_gram30_checked

def box23860_14_gram24 : Tree 12 := .split 3 0x7032405154b1 0 5 (196283042545010) box23860_14_gram25 box23860_14_gram28
private theorem box23860_14_gram24_checked : box23860_14_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram24_run box23860_14_gram24_left_eq box23860_14_gram24_right_eq box23860_14_gram25_checked box23860_14_gram28_checked

def box23860_14_gram18 : Tree 12 := .split 2 0x95305310 1 11 (79087867400195) box23860_14_gram19 box23860_14_gram24
private theorem box23860_14_gram18_checked : box23860_14_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram18_run box23860_14_gram18_left_eq box23860_14_gram18_right_eq box23860_14_gram19_checked box23860_14_gram24_checked

def box23860_14_gram8 : Tree 12 := .split 4 0x4321425354b14251 0 5 (186007432649512) box23860_14_gram9 box23860_14_gram18
theorem box23860_14_gram8_checked : box23860_14_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram8_run box23860_14_gram8_left_eq box23860_14_gram8_right_eq box23860_14_gram9_checked box23860_14_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
