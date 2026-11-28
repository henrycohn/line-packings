module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram160_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram161_run0 : Option (Grid 11) := box36653_6_gram161_run0Rows.map Grid.ofRows
private theorem box36653_6_gram161_run0_eq : (box36653_6_gram160_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram161_run0 := by decide +kernel

private theorem box36653_6_gram161_run : box36653_6_gram160_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram161_run0 :=
  box36653_6_gram161_run0_eq

private def box36653_6_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram161_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram161_left : Option (Grid 11) := box36653_6_gram161_leftRows.map Grid.ofRows
private theorem box36653_6_gram161_left_eq : splitChild? row36653Orientation.signs box36653_6_gram161_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram161_left := by decide +kernel

private def box36653_6_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram161_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram161_right : Option (Grid 11) := box36653_6_gram161_rightRows.map Grid.ofRows
private theorem box36653_6_gram161_right_eq : splitChild? row36653Orientation.signs box36653_6_gram161_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram161_right := by decide +kernel

private def box36653_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram161_left.bind (run row36653Orientation.signs 8 0x60526520a28561846052405165a854a882a581a5))).map Grid.toRows)
private def box36653_6_gram162_run0 : Option (Grid 11) := box36653_6_gram162_run0Rows.map Grid.ofRows
private theorem box36653_6_gram162_run0_eq : (box36653_6_gram161_left.bind (run row36653Orientation.signs 8 0x60526520a28561846052405165a854a882a581a5)) = box36653_6_gram162_run0 := by decide +kernel

private def box36653_6_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram162_run0.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_6_gram162_run8 : Option (Grid 11) := box36653_6_gram162_run8Rows.map Grid.ofRows
private theorem box36653_6_gram162_run8_eq : (box36653_6_gram162_run0.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_6_gram162_run8 := by decide +kernel

private theorem box36653_6_gram162_run : box36653_6_gram161_left.bind (run row36653Orientation.signs 10 0x60526520a28561846052405165a854a882a581a5) = box36653_6_gram162_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x60526520a28561846052405165a854a882a581a5 box36653_6_gram162_run0_eq (box36653_6_gram162_run8_eq)

private def box36653_6_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram162_run8 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram162_left : Option (Grid 11) := box36653_6_gram162_leftRows.map Grid.ofRows
private theorem box36653_6_gram162_left_eq : splitChild? row36653Orientation.signs box36653_6_gram162_run8 0 0 0 5 (171787356780042) false = box36653_6_gram162_left := by decide +kernel

private def box36653_6_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram162_run8 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram162_right : Option (Grid 11) := box36653_6_gram162_rightRows.map Grid.ofRows
private theorem box36653_6_gram162_right_eq : splitChild? row36653Orientation.signs box36653_6_gram162_run8 0 0 0 5 (171787356780042) true = box36653_6_gram162_right := by decide +kernel

private def box36653_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram162_left.bind (run row36653Orientation.signs 8 0x64a06480a685a0838063a05260526520))).map Grid.toRows)
private def box36653_6_gram163_run0 : Option (Grid 11) := box36653_6_gram163_run0Rows.map Grid.ofRows
private theorem box36653_6_gram163_run0_eq : (box36653_6_gram162_left.bind (run row36653Orientation.signs 8 0x64a06480a685a0838063a05260526520)) = box36653_6_gram163_run0 := by decide +kernel

private theorem box36653_6_gram163_run : box36653_6_gram162_left.bind (run row36653Orientation.signs 8 0x64a06480a685a0838063a05260526520) = box36653_6_gram163_run0 :=
  box36653_6_gram163_run0_eq

def box36653_6_gram163 : Tree 11 := .close 8 0x64a06480a685a0838063a05260526520
private theorem box36653_6_gram163_checked : box36653_6_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram162_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram163_run (by decide +kernel)

private def box36653_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram162_right.bind (run row36653Orientation.signs 8 0x408380634063436164803160613064a8a6856052405131806520))).map Grid.toRows)
private def box36653_6_gram164_run0 : Option (Grid 11) := box36653_6_gram164_run0Rows.map Grid.ofRows
private theorem box36653_6_gram164_run0_eq : (box36653_6_gram162_right.bind (run row36653Orientation.signs 8 0x408380634063436164803160613064a8a6856052405131806520)) = box36653_6_gram164_run0 := by decide +kernel

private def box36653_6_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram164_run0.bind (run row36653Orientation.signs 5 0x40838063406343616480))).map Grid.toRows)
private def box36653_6_gram164_run8 : Option (Grid 11) := box36653_6_gram164_run8Rows.map Grid.ofRows
private theorem box36653_6_gram164_run8_eq : (box36653_6_gram164_run0.bind (run row36653Orientation.signs 5 0x40838063406343616480)) = box36653_6_gram164_run8 := by decide +kernel

private theorem box36653_6_gram164_run : box36653_6_gram162_right.bind (run row36653Orientation.signs 13 0x408380634063436164803160613064a8a6856052405131806520) = box36653_6_gram164_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x408380634063436164803160613064a8a6856052405131806520 box36653_6_gram164_run0_eq (box36653_6_gram164_run8_eq)

def box36653_6_gram164 : Tree 11 := .close 13 0x408380634063436164803160613064a8a6856052405131806520
private theorem box36653_6_gram164_checked : box36653_6_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram162_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram164_run (by decide +kernel)

def box36653_6_gram162 : Tree 11 := .split 10 0x60526520a28561846052405165a854a882a581a5 0 5 (171787356780042) box36653_6_gram163 box36653_6_gram164
private theorem box36653_6_gram162_checked : box36653_6_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram162_run box36653_6_gram162_left_eq box36653_6_gram162_right_eq box36653_6_gram163_checked box36653_6_gram164_checked

private theorem box36653_6_gram165_run : box36653_6_gram161_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram161_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram161_right

private def box36653_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram161_right 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram165_left : Option (Grid 11) := box36653_6_gram165_leftRows.map Grid.ofRows
private theorem box36653_6_gram165_left_eq : splitChild? row36653Orientation.signs box36653_6_gram161_right 0 0 0 5 (171787356780042) false = box36653_6_gram165_left := by decide +kernel

private def box36653_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram161_right 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram165_right : Option (Grid 11) := box36653_6_gram165_rightRows.map Grid.ofRows
private theorem box36653_6_gram165_right_eq : splitChild? row36653Orientation.signs box36653_6_gram161_right 0 0 0 5 (171787356780042) true = box36653_6_gram165_right := by decide +kernel

private def box36653_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram165_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram166_run0 : Option (Grid 11) := box36653_6_gram166_run0Rows.map Grid.ofRows
private theorem box36653_6_gram166_run0_eq : (box36653_6_gram165_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram166_run0 := by decide +kernel

private theorem box36653_6_gram166_run : box36653_6_gram165_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram166_run0 :=
  box36653_6_gram166_run0_eq

private def box36653_6_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram166_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram166_left : Option (Grid 11) := box36653_6_gram166_leftRows.map Grid.ofRows
private theorem box36653_6_gram166_left_eq : splitChild? row36653Orientation.signs box36653_6_gram166_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram166_left := by decide +kernel

private def box36653_6_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram166_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram166_right : Option (Grid 11) := box36653_6_gram166_rightRows.map Grid.ofRows
private theorem box36653_6_gram166_right_eq : splitChild? row36653Orientation.signs box36653_6_gram166_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram166_right := by decide +kernel

private def box36653_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram166_left.bind (run row36653Orientation.signs 8 0x54205410421042a64286408660a4405164a0a680a085a0526052a28565828250821065a88150))).map Grid.toRows)
private def box36653_6_gram167_run0 : Option (Grid 11) := box36653_6_gram167_run0Rows.map Grid.ofRows
private theorem box36653_6_gram167_run0_eq : (box36653_6_gram166_left.bind (run row36653Orientation.signs 8 0x54205410421042a64286408660a4405164a0a680a085a0526052a28565828250821065a88150)) = box36653_6_gram167_run0 := by decide +kernel

private def box36653_6_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram167_run0.bind (run row36653Orientation.signs 8 0x54205410421042a64286408660a4405164a0a680a085))).map Grid.toRows)
private def box36653_6_gram167_run8 : Option (Grid 11) := box36653_6_gram167_run8Rows.map Grid.ofRows
private theorem box36653_6_gram167_run8_eq : (box36653_6_gram167_run0.bind (run row36653Orientation.signs 8 0x54205410421042a64286408660a4405164a0a680a085)) = box36653_6_gram167_run8 := by decide +kernel

private def box36653_6_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram167_run8.bind (run row36653Orientation.signs 3 0x542054104210))).map Grid.toRows)
private def box36653_6_gram167_run16 : Option (Grid 11) := box36653_6_gram167_run16Rows.map Grid.ofRows
private theorem box36653_6_gram167_run16_eq : (box36653_6_gram167_run8.bind (run row36653Orientation.signs 3 0x542054104210)) = box36653_6_gram167_run16 := by decide +kernel

private theorem box36653_6_gram167_run : box36653_6_gram166_left.bind (run row36653Orientation.signs 19 0x54205410421042a64286408660a4405164a0a680a085a0526052a28565828250821065a88150) = box36653_6_gram167_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x54205410421042a64286408660a4405164a0a680a085a0526052a28565828250821065a88150 box36653_6_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x54205410421042a64286408660a4405164a0a680a085 box36653_6_gram167_run8_eq (box36653_6_gram167_run16_eq))

def box36653_6_gram167 : Tree 11 := .close 19 0x54205410421042a64286408660a4405164a0a680a085a0526052a28565828250821065a88150
private theorem box36653_6_gram167_checked : box36653_6_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram166_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram167_run (by decide +kernel)

private def box36653_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram166_right.bind (run row36653Orientation.signs 8 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a05260525310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_6_gram168_run0 : Option (Grid 11) := box36653_6_gram168_run0Rows.map Grid.ofRows
private theorem box36653_6_gram168_run0_eq : (box36653_6_gram166_right.bind (run row36653Orientation.signs 8 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a05260525310321053a8a386a685a2856582318082508150)) = box36653_6_gram168_run0 := by decide +kernel

private def box36653_6_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram168_run0.bind (run row36653Orientation.signs 8 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a052605253103210))).map Grid.toRows)
private def box36653_6_gram168_run8 : Option (Grid 11) := box36653_6_gram168_run8Rows.map Grid.ofRows
private theorem box36653_6_gram168_run8_eq : (box36653_6_gram168_run0.bind (run row36653Orientation.signs 8 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a052605253103210)) = box36653_6_gram168_run8 := by decide +kernel

private def box36653_6_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram168_run8.bind (run row36653Orientation.signs 8 0x504154a640a6a6856532325053a8a3656532))).map Grid.toRows)
private def box36653_6_gram168_run16 : Option (Grid 11) := box36653_6_gram168_run16Rows.map Grid.ofRows
private theorem box36653_6_gram168_run16_eq : (box36653_6_gram168_run8.bind (run row36653Orientation.signs 8 0x504154a640a6a6856532325053a8a3656532)) = box36653_6_gram168_run16 := by decide +kernel

private def box36653_6_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram168_run16.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_6_gram168_run24 : Option (Grid 11) := box36653_6_gram168_run24Rows.map Grid.ofRows
private theorem box36653_6_gram168_run24_eq : (box36653_6_gram168_run16.bind (run row36653Orientation.signs 1 0x5041)) = box36653_6_gram168_run24 := by decide +kernel

private theorem box36653_6_gram168_run : box36653_6_gram166_right.bind (run row36653Orientation.signs 25 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a05260525310321053a8a386a685a2856582318082508150) = box36653_6_gram168_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a05260525310321053a8a386a685a2856582318082508150 box36653_6_gram168_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a052605253103210 box36653_6_gram168_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504154a640a6a6856532325053a8a3656532 box36653_6_gram168_run16_eq (box36653_6_gram168_run24_eq)))

def box36653_6_gram168 : Tree 11 := .close 25 0x504154a640a6a6856532325053a8a3656532a68053a8a085a365a05260525310321053a8a386a685a2856582318082508150
private theorem box36653_6_gram168_checked : box36653_6_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram166_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram168_run (by decide +kernel)

def box36653_6_gram166 : Tree 11 := .split 1 0x2150 5 8 (-120908491555489) box36653_6_gram167 box36653_6_gram168
private theorem box36653_6_gram166_checked : box36653_6_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram165_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram166_run box36653_6_gram166_left_eq box36653_6_gram166_right_eq box36653_6_gram167_checked box36653_6_gram168_checked

private def box36653_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram165_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram169_run0 : Option (Grid 11) := box36653_6_gram169_run0Rows.map Grid.ofRows
private theorem box36653_6_gram169_run0_eq : (box36653_6_gram165_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram169_run0 := by decide +kernel

private theorem box36653_6_gram169_run : box36653_6_gram165_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram169_run0 :=
  box36653_6_gram169_run0_eq

private def box36653_6_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram169_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram169_left : Option (Grid 11) := box36653_6_gram169_leftRows.map Grid.ofRows
private theorem box36653_6_gram169_left_eq : splitChild? row36653Orientation.signs box36653_6_gram169_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram169_left := by decide +kernel

private def box36653_6_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram169_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram169_right : Option (Grid 11) := box36653_6_gram169_rightRows.map Grid.ofRows
private theorem box36653_6_gram169_right_eq : splitChild? row36653Orientation.signs box36653_6_gram169_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram169_right := by decide +kernel

private def box36653_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram169_left.bind (run row36653Orientation.signs 4 0xa052605265a8a285))).map Grid.toRows)
private def box36653_6_gram170_run0 : Option (Grid 11) := box36653_6_gram170_run0Rows.map Grid.ofRows
private theorem box36653_6_gram170_run0_eq : (box36653_6_gram169_left.bind (run row36653Orientation.signs 4 0xa052605265a8a285)) = box36653_6_gram170_run0 := by decide +kernel

private theorem box36653_6_gram170_run : box36653_6_gram169_left.bind (run row36653Orientation.signs 4 0xa052605265a8a285) = box36653_6_gram170_run0 :=
  box36653_6_gram170_run0_eq

private def box36653_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram170_run0 0 0 0 8 (19150761106380) false).map Grid.toRows)
private def box36653_6_gram170_left : Option (Grid 11) := box36653_6_gram170_leftRows.map Grid.ofRows
private theorem box36653_6_gram170_left_eq : splitChild? row36653Orientation.signs box36653_6_gram170_run0 0 0 0 8 (19150761106380) false = box36653_6_gram170_left := by decide +kernel

private def box36653_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram170_run0 0 0 0 8 (19150761106380) true).map Grid.toRows)
private def box36653_6_gram170_right : Option (Grid 11) := box36653_6_gram170_rightRows.map Grid.ofRows
private theorem box36653_6_gram170_right_eq : splitChild? row36653Orientation.signs box36653_6_gram170_run0 0 0 0 8 (19150761106380) true = box36653_6_gram170_right := by decide +kernel

private def box36653_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram170_left.bind (run row36653Orientation.signs 2 0x50626083))).map Grid.toRows)
private def box36653_6_gram171_run0 : Option (Grid 11) := box36653_6_gram171_run0Rows.map Grid.ofRows
private theorem box36653_6_gram171_run0_eq : (box36653_6_gram170_left.bind (run row36653Orientation.signs 2 0x50626083)) = box36653_6_gram171_run0 := by decide +kernel

private theorem box36653_6_gram171_run : box36653_6_gram170_left.bind (run row36653Orientation.signs 2 0x50626083) = box36653_6_gram171_run0 :=
  box36653_6_gram171_run0_eq

def box36653_6_gram171 : Tree 11 := .close 2 0x50626083
private theorem box36653_6_gram171_checked : box36653_6_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram170_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram171_run (by decide +kernel)

private def box36653_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram170_right.bind (run row36653Orientation.signs 8 0xa08364a8a386a685605265206052652060526520))).map Grid.toRows)
private def box36653_6_gram172_run0 : Option (Grid 11) := box36653_6_gram172_run0Rows.map Grid.ofRows
private theorem box36653_6_gram172_run0_eq : (box36653_6_gram170_right.bind (run row36653Orientation.signs 8 0xa08364a8a386a685605265206052652060526520)) = box36653_6_gram172_run0 := by decide +kernel

private def box36653_6_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram172_run0.bind (run row36653Orientation.signs 2 0xa08364a8))).map Grid.toRows)
private def box36653_6_gram172_run8 : Option (Grid 11) := box36653_6_gram172_run8Rows.map Grid.ofRows
private theorem box36653_6_gram172_run8_eq : (box36653_6_gram172_run0.bind (run row36653Orientation.signs 2 0xa08364a8)) = box36653_6_gram172_run8 := by decide +kernel

private theorem box36653_6_gram172_run : box36653_6_gram170_right.bind (run row36653Orientation.signs 10 0xa08364a8a386a685605265206052652060526520) = box36653_6_gram172_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa08364a8a386a685605265206052652060526520 box36653_6_gram172_run0_eq (box36653_6_gram172_run8_eq)

private def box36653_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram172_run8 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram172_left : Option (Grid 11) := box36653_6_gram172_leftRows.map Grid.ofRows
private theorem box36653_6_gram172_left_eq : splitChild? row36653Orientation.signs box36653_6_gram172_run8 0 0 0 5 (184507073086180) false = box36653_6_gram172_left := by decide +kernel

private def box36653_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram172_run8 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram172_right : Option (Grid 11) := box36653_6_gram172_rightRows.map Grid.ofRows
private theorem box36653_6_gram172_right_eq : splitChild? row36653Orientation.signs box36653_6_gram172_run8 0 0 0 5 (184507073086180) true = box36653_6_gram172_right := by decide +kernel

private def box36653_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram172_left.bind (run row36653Orientation.signs 8 0x803282613261316061206184825081502150))).map Grid.toRows)
private def box36653_6_gram173_run0 : Option (Grid 11) := box36653_6_gram173_run0Rows.map Grid.ofRows
private theorem box36653_6_gram173_run0_eq : (box36653_6_gram172_left.bind (run row36653Orientation.signs 8 0x803282613261316061206184825081502150)) = box36653_6_gram173_run0 := by decide +kernel

private def box36653_6_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram173_run0.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_6_gram173_run8 : Option (Grid 11) := box36653_6_gram173_run8Rows.map Grid.ofRows
private theorem box36653_6_gram173_run8_eq : (box36653_6_gram173_run0.bind (run row36653Orientation.signs 1 0x8032)) = box36653_6_gram173_run8 := by decide +kernel

private theorem box36653_6_gram173_run : box36653_6_gram172_left.bind (run row36653Orientation.signs 9 0x803282613261316061206184825081502150) = box36653_6_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x803282613261316061206184825081502150 box36653_6_gram173_run0_eq (box36653_6_gram173_run8_eq)

def box36653_6_gram173 : Tree 11 := .close 9 0x803282613261316061206184825081502150
private theorem box36653_6_gram173_checked : box36653_6_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram172_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram173_run (by decide +kernel)

private def box36653_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram172_right.bind (run row36653Orientation.signs 8 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a68561846052405131808250815021506520))).map Grid.toRows)
private def box36653_6_gram174_run0 : Option (Grid 11) := box36653_6_gram174_run0Rows.map Grid.ofRows
private theorem box36653_6_gram174_run0_eq : (box36653_6_gram172_right.bind (run row36653Orientation.signs 8 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a68561846052405131808250815021506520)) = box36653_6_gram174_run0 := by decide +kernel

private def box36653_6_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram174_run0.bind (run row36653Orientation.signs 8 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a685))).map Grid.toRows)
private def box36653_6_gram174_run8 : Option (Grid 11) := box36653_6_gram174_run8Rows.map Grid.ofRows
private theorem box36653_6_gram174_run8_eq : (box36653_6_gram174_run0.bind (run row36653Orientation.signs 8 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a685)) = box36653_6_gram174_run8 := by decide +kernel

private def box36653_6_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram174_run8.bind (run row36653Orientation.signs 8 0x5041402142104286218640866184826364a261323261))).map Grid.toRows)
private def box36653_6_gram174_run16 : Option (Grid 11) := box36653_6_gram174_run16Rows.map Grid.ofRows
private theorem box36653_6_gram174_run16_eq : (box36653_6_gram174_run8.bind (run row36653Orientation.signs 8 0x5041402142104286218640866184826364a261323261)) = box36653_6_gram174_run16 := by decide +kernel

private def box36653_6_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram174_run16.bind (run row36653Orientation.signs 3 0x504140214210))).map Grid.toRows)
private def box36653_6_gram174_run24 : Option (Grid 11) := box36653_6_gram174_run24Rows.map Grid.ofRows
private theorem box36653_6_gram174_run24_eq : (box36653_6_gram174_run16.bind (run row36653Orientation.signs 3 0x504140214210)) = box36653_6_gram174_run24 := by decide +kernel

private theorem box36653_6_gram174_run : box36653_6_gram172_right.bind (run row36653Orientation.signs 27 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a68561846052405131808250815021506520) = box36653_6_gram174_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a68561846052405131808250815021506520 box36653_6_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a685 box36653_6_gram174_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x5041402142104286218640866184826364a261323261 box36653_6_gram174_run16_eq (box36653_6_gram174_run24_eq)))

def box36653_6_gram174 : Tree 11 := .close 27 0x5041402142104286218640866184826364a2613232616180326031606120421040a64286a68561846052405131808250815021506520
private theorem box36653_6_gram174_checked : box36653_6_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram172_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram174_run (by decide +kernel)

def box36653_6_gram172 : Tree 11 := .split 10 0xa08364a8a386a685605265206052652060526520 0 5 (184507073086180) box36653_6_gram173 box36653_6_gram174
private theorem box36653_6_gram172_checked : box36653_6_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram170_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram172_run box36653_6_gram172_left_eq box36653_6_gram172_right_eq box36653_6_gram173_checked box36653_6_gram174_checked

def box36653_6_gram170 : Tree 11 := .split 4 0xa052605265a8a285 0 8 (19150761106380) box36653_6_gram171 box36653_6_gram172
private theorem box36653_6_gram170_checked : box36653_6_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram169_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram170_run box36653_6_gram170_left_eq box36653_6_gram170_right_eq box36653_6_gram171_checked box36653_6_gram172_checked

private def box36653_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram169_right.bind (run row36653Orientation.signs 6 0xa0525310a285658231808250))).map Grid.toRows)
private def box36653_6_gram175_run0 : Option (Grid 11) := box36653_6_gram175_run0Rows.map Grid.ofRows
private theorem box36653_6_gram175_run0_eq : (box36653_6_gram169_right.bind (run row36653Orientation.signs 6 0xa0525310a285658231808250)) = box36653_6_gram175_run0 := by decide +kernel

private theorem box36653_6_gram175_run : box36653_6_gram169_right.bind (run row36653Orientation.signs 6 0xa0525310a285658231808250) = box36653_6_gram175_run0 :=
  box36653_6_gram175_run0_eq

private def box36653_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram175_run0 0 0 0 8 (19150761106380) false).map Grid.toRows)
private def box36653_6_gram175_left : Option (Grid 11) := box36653_6_gram175_leftRows.map Grid.ofRows
private theorem box36653_6_gram175_left_eq : splitChild? row36653Orientation.signs box36653_6_gram175_run0 0 0 0 8 (19150761106380) false = box36653_6_gram175_left := by decide +kernel

private def box36653_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram175_run0 0 0 0 8 (19150761106380) true).map Grid.toRows)
private def box36653_6_gram175_right : Option (Grid 11) := box36653_6_gram175_rightRows.map Grid.ofRows
private theorem box36653_6_gram175_right_eq : splitChild? row36653Orientation.signs box36653_6_gram175_run0 0 0 0 8 (19150761106380) true = box36653_6_gram175_right := by decide +kernel

private def box36653_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram175_left.bind (run row36653Orientation.signs 8 0x504154a6408664a0a6806520a685a08560836052653240815380328082508150))).map Grid.toRows)
private def box36653_6_gram176_run0 : Option (Grid 11) := box36653_6_gram176_run0Rows.map Grid.ofRows
private theorem box36653_6_gram176_run0_eq : (box36653_6_gram175_left.bind (run row36653Orientation.signs 8 0x504154a6408664a0a6806520a685a08560836052653240815380328082508150)) = box36653_6_gram176_run0 := by decide +kernel

private def box36653_6_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram176_run0.bind (run row36653Orientation.signs 8 0x504154a6408664a0a6806520a685a085))).map Grid.toRows)
private def box36653_6_gram176_run8 : Option (Grid 11) := box36653_6_gram176_run8Rows.map Grid.ofRows
private theorem box36653_6_gram176_run8_eq : (box36653_6_gram176_run0.bind (run row36653Orientation.signs 8 0x504154a6408664a0a6806520a685a085)) = box36653_6_gram176_run8 := by decide +kernel

private theorem box36653_6_gram176_run : box36653_6_gram175_left.bind (run row36653Orientation.signs 16 0x504154a6408664a0a6806520a685a08560836052653240815380328082508150) = box36653_6_gram176_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x504154a6408664a0a6806520a685a08560836052653240815380328082508150 box36653_6_gram176_run0_eq (box36653_6_gram176_run8_eq)

def box36653_6_gram176 : Tree 11 := .close 16 0x504154a6408664a0a6806520a685a08560836052653240815380328082508150
private theorem box36653_6_gram176_checked : box36653_6_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram176_run (by decide +kernel)

private def box36653_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram175_right.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a05260525310a685a2856582318082508150))).map Grid.toRows)
private def box36653_6_gram177_run0 : Option (Grid 11) := box36653_6_gram177_run0Rows.map Grid.ofRows
private theorem box36653_6_gram177_run0_eq : (box36653_6_gram175_right.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a05260525310a685a2856582318082508150)) = box36653_6_gram177_run0 := by decide +kernel

private def box36653_6_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run0.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a052))).map Grid.toRows)
private def box36653_6_gram177_run8 : Option (Grid 11) := box36653_6_gram177_run8Rows.map Grid.ofRows
private theorem box36653_6_gram177_run8_eq : (box36653_6_gram177_run0.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a052)) = box36653_6_gram177_run8 := by decide +kernel

private def box36653_6_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run8.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a14242104286))).map Grid.toRows)
private def box36653_6_gram177_run16 : Option (Grid 11) := box36653_6_gram177_run16Rows.map Grid.ofRows
private theorem box36653_6_gram177_run16_eq : (box36653_6_gram177_run8.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a14242104286)) = box36653_6_gram177_run16 := by decide +kernel

private def box36653_6_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run16.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a36560526520))).map Grid.toRows)
private def box36653_6_gram177_run24 : Option (Grid 11) := box36653_6_gram177_run24Rows.map Grid.ofRows
private theorem box36653_6_gram177_run24_eq : (box36653_6_gram177_run16.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a36560526520)) = box36653_6_gram177_run24 := by decide +kernel

private def box36653_6_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run24.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083))).map Grid.toRows)
private def box36653_6_gram177_run32 : Option (Grid 11) := box36653_6_gram177_run32Rows.map Grid.ofRows
private theorem box36653_6_gram177_run32_eq : (box36653_6_gram177_run24.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083)) = box36653_6_gram177_run32 := by decide +kernel

private def box36653_6_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run32.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a142))).map Grid.toRows)
private def box36653_6_gram177_run40 : Option (Grid 11) := box36653_6_gram177_run40Rows.map Grid.ofRows
private theorem box36653_6_gram177_run40_eq : (box36653_6_gram177_run32.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a142)) = box36653_6_gram177_run40 := by decide +kernel

private def box36653_6_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run40.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a68065204210))).map Grid.toRows)
private def box36653_6_gram177_run48 : Option (Grid 11) := box36653_6_gram177_run48Rows.map Grid.ofRows
private theorem box36653_6_gram177_run48_eq : (box36653_6_gram177_run40.bind (run row36653Orientation.signs 8 0x40a6428681a560a46184a0836052a142405164a0a68065204210)) = box36653_6_gram177_run48 := by decide +kernel

private def box36653_6_gram177_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_run48.bind (run row36653Orientation.signs 5 0x40a6428681a560a46184))).map Grid.toRows)
private def box36653_6_gram177_run56 : Option (Grid 11) := box36653_6_gram177_run56Rows.map Grid.ofRows
private theorem box36653_6_gram177_run56_eq : (box36653_6_gram177_run48.bind (run row36653Orientation.signs 5 0x40a6428681a560a46184)) = box36653_6_gram177_run56 := by decide +kernel

private theorem box36653_6_gram177_run : box36653_6_gram175_right.bind (run row36653Orientation.signs 61 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a05260525310a685a2856582318082508150) = box36653_6_gram177_run56 :=
  run_from_eq row36653Orientation.signs 8 53 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a05260525310a685a2856582318082508150 box36653_6_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 45 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a052 box36653_6_gram177_run8_eq (run_from_eq row36653Orientation.signs 8 37 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a14242104286 box36653_6_gram177_run16_eq (run_from_eq row36653Orientation.signs 8 29 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a36560526520 box36653_6_gram177_run24_eq (run_from_eq row36653Orientation.signs 8 21 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083 box36653_6_gram177_run32_eq (run_from_eq row36653Orientation.signs 8 13 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a142 box36653_6_gram177_run40_eq (run_from_eq row36653Orientation.signs 8 5 0x40a6428681a560a46184a0836052a142405164a0a68065204210 box36653_6_gram177_run48_eq (box36653_6_gram177_run56_eq)))))))

private def box36653_6_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram177_run56 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram177_left : Option (Grid 11) := box36653_6_gram177_leftRows.map Grid.ofRows
private theorem box36653_6_gram177_left_eq : splitChild? row36653Orientation.signs box36653_6_gram177_run56 0 0 0 5 (184507073086180) false = box36653_6_gram177_left := by decide +kernel

private def box36653_6_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram177_run56 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram177_right : Option (Grid 11) := box36653_6_gram177_rightRows.map Grid.ofRows
private theorem box36653_6_gram177_right_eq : splitChild? row36653Orientation.signs box36653_6_gram177_run56 0 0 0 5 (184507073086180) true = box36653_6_gram177_right := by decide +kernel

private def box36653_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_left.bind (run row36653Orientation.signs 8 0x61a5a68561848162a14242a064802150652061204210))).map Grid.toRows)
private def box36653_6_gram178_run0 : Option (Grid 11) := box36653_6_gram178_run0Rows.map Grid.ofRows
private theorem box36653_6_gram178_run0_eq : (box36653_6_gram177_left.bind (run row36653Orientation.signs 8 0x61a5a68561848162a14242a064802150652061204210)) = box36653_6_gram178_run0 := by decide +kernel

private def box36653_6_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram178_run0.bind (run row36653Orientation.signs 3 0x61a5a6856184))).map Grid.toRows)
private def box36653_6_gram178_run8 : Option (Grid 11) := box36653_6_gram178_run8Rows.map Grid.ofRows
private theorem box36653_6_gram178_run8_eq : (box36653_6_gram178_run0.bind (run row36653Orientation.signs 3 0x61a5a6856184)) = box36653_6_gram178_run8 := by decide +kernel

private theorem box36653_6_gram178_run : box36653_6_gram177_left.bind (run row36653Orientation.signs 11 0x61a5a68561848162a14242a064802150652061204210) = box36653_6_gram178_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61a5a68561848162a14242a064802150652061204210 box36653_6_gram178_run0_eq (box36653_6_gram178_run8_eq)

def box36653_6_gram178 : Tree 11 := .close 11 0x61a5a68561848162a14242a064802150652061204210
private theorem box36653_6_gram178_checked : box36653_6_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram177_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram178_run (by decide +kernel)

private def box36653_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram177_right.bind (run row36653Orientation.signs 8 0xa165618481626152a14242a0a6806480215065204210))).map Grid.toRows)
private def box36653_6_gram179_run0 : Option (Grid 11) := box36653_6_gram179_run0Rows.map Grid.ofRows
private theorem box36653_6_gram179_run0_eq : (box36653_6_gram177_right.bind (run row36653Orientation.signs 8 0xa165618481626152a14242a0a6806480215065204210)) = box36653_6_gram179_run0 := by decide +kernel

private def box36653_6_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram179_run0.bind (run row36653Orientation.signs 3 0xa16561848162))).map Grid.toRows)
private def box36653_6_gram179_run8 : Option (Grid 11) := box36653_6_gram179_run8Rows.map Grid.ofRows
private theorem box36653_6_gram179_run8_eq : (box36653_6_gram179_run0.bind (run row36653Orientation.signs 3 0xa16561848162)) = box36653_6_gram179_run8 := by decide +kernel

private theorem box36653_6_gram179_run : box36653_6_gram177_right.bind (run row36653Orientation.signs 11 0xa165618481626152a14242a0a6806480215065204210) = box36653_6_gram179_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa165618481626152a14242a0a6806480215065204210 box36653_6_gram179_run0_eq (box36653_6_gram179_run8_eq)

def box36653_6_gram179 : Tree 11 := .close 11 0xa165618481626152a14242a0a6806480215065204210
private theorem box36653_6_gram179_checked : box36653_6_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram177_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram179_run (by decide +kernel)

def box36653_6_gram177 : Tree 11 := .split 61 0x40a6428681a560a46184a0836052a142405164a0a6806520421040a6428681a5a36560a4a0836052a14254a164a0a680a3606520428660a4a083605264a0a680a3606520a3656052652060a4a1424251405154a1a1424210428664a0a180a083a3654051a680a085a05260525310a685a2856582318082508150 0 5 (184507073086180) box36653_6_gram178 box36653_6_gram179
private theorem box36653_6_gram177_checked : box36653_6_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram175_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram177_run box36653_6_gram177_left_eq box36653_6_gram177_right_eq box36653_6_gram178_checked box36653_6_gram179_checked

def box36653_6_gram175 : Tree 11 := .split 6 0xa0525310a285658231808250 0 8 (19150761106380) box36653_6_gram176 box36653_6_gram177
private theorem box36653_6_gram175_checked : box36653_6_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram169_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram175_run box36653_6_gram175_left_eq box36653_6_gram175_right_eq box36653_6_gram176_checked box36653_6_gram177_checked

def box36653_6_gram169 : Tree 11 := .split 1 0x2150 5 8 (-120908491555489) box36653_6_gram170 box36653_6_gram175
private theorem box36653_6_gram169_checked : box36653_6_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram165_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram169_run box36653_6_gram169_left_eq box36653_6_gram169_right_eq box36653_6_gram170_checked box36653_6_gram175_checked

def box36653_6_gram165 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram166 box36653_6_gram169
private theorem box36653_6_gram165_checked : box36653_6_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram165_run box36653_6_gram165_left_eq box36653_6_gram165_right_eq box36653_6_gram166_checked box36653_6_gram169_checked

def box36653_6_gram161 : Tree 11 := .split 1 0xa083 5 8 (-146347924167766) box36653_6_gram162 box36653_6_gram165
theorem box36653_6_gram161_checked : box36653_6_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram160_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram161_run box36653_6_gram161_left_eq box36653_6_gram161_right_eq box36653_6_gram162_checked box36653_6_gram165_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
