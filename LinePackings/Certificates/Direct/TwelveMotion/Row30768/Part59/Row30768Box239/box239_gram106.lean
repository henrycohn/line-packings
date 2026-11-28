module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

/-! # Motion replay on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram92_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box239_gram106_run0 : Option (Grid 12) := box239_gram106_run0Rows.map Grid.ofRows
private theorem box239_gram106_run0_eq : (box239_gram92_right.bind (run (encodedSigns sides) 1 0x9853)) = box239_gram106_run0 := by decide +kernel

private theorem box239_gram106_run : box239_gram92_right.bind (run (encodedSigns sides) 1 0x9853) = box239_gram106_run0 :=
  box239_gram106_run0_eq

private def box239_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram106_run0 0 0 1 3 (92240117424275) false).map Grid.toRows)
private def box239_gram106_left : Option (Grid 12) := box239_gram106_leftRows.map Grid.ofRows
private theorem box239_gram106_left_eq : splitChild? (encodedSigns sides) box239_gram106_run0 0 0 1 3 (92240117424275) false = box239_gram106_left := by decide +kernel

private def box239_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram106_run0 0 0 1 3 (92240117424275) true).map Grid.toRows)
private def box239_gram106_right : Option (Grid 12) := box239_gram106_rightRows.map Grid.ofRows
private theorem box239_gram106_right_eq : splitChild? (encodedSigns sides) box239_gram106_run0 0 0 1 3 (92240117424275) true = box239_gram106_right := by decide +kernel

private def box239_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram106_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031))).map Grid.toRows)
private def box239_gram107_run0 : Option (Grid 12) := box239_gram107_run0Rows.map Grid.ofRows
private theorem box239_gram107_run0_eq : (box239_gram106_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031)) = box239_gram107_run0 := by decide +kernel

private theorem box239_gram107_run : box239_gram106_left.bind (run (encodedSigns sides) 7 0x6310a98560838053631080955031) = box239_gram107_run0 :=
  box239_gram107_run0_eq

private def box239_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram107_run0 0 0 3 5 (-81956954867581) false).map Grid.toRows)
private def box239_gram107_left : Option (Grid 12) := box239_gram107_leftRows.map Grid.ofRows
private theorem box239_gram107_left_eq : splitChild? (encodedSigns sides) box239_gram107_run0 0 0 3 5 (-81956954867581) false = box239_gram107_left := by decide +kernel

private def box239_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram107_run0 0 0 3 5 (-81956954867581) true).map Grid.toRows)
private def box239_gram107_right : Option (Grid 12) := box239_gram107_rightRows.map Grid.ofRows
private theorem box239_gram107_right_eq : splitChild? (encodedSigns sides) box239_gram107_run0 0 0 3 5 (-81956954867581) true = box239_gram107_right := by decide +kernel

private def box239_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram107_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box239_gram108_run0 : Option (Grid 12) := box239_gram108_run0Rows.map Grid.ofRows
private theorem box239_gram108_run0_eq : (box239_gram107_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box239_gram108_run0 := by decide +kernel

private theorem box239_gram108_run : box239_gram107_left.bind (run (encodedSigns sides) 3 0x918398538153) = box239_gram108_run0 :=
  box239_gram108_run0_eq

private def box239_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram108_run0 0 0 1 3 (81772310477753) false).map Grid.toRows)
private def box239_gram108_left : Option (Grid 12) := box239_gram108_leftRows.map Grid.ofRows
private theorem box239_gram108_left_eq : splitChild? (encodedSigns sides) box239_gram108_run0 0 0 1 3 (81772310477753) false = box239_gram108_left := by decide +kernel

private def box239_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram108_run0 0 0 1 3 (81772310477753) true).map Grid.toRows)
private def box239_gram108_right : Option (Grid 12) := box239_gram108_rightRows.map Grid.ofRows
private theorem box239_gram108_right_eq : splitChild? (encodedSigns sides) box239_gram108_run0 0 0 1 3 (81772310477753) true = box239_gram108_right := by decide +kernel

private def box239_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram108_left.bind (run (encodedSigns sides) 32 0x403143a6819573a4715491737082873164317540731043a673a47154708263818731753164314031731043a6819573a47154708287317531643143a673a46381a731643175909083a163915381538053a1434351503173106310))).map Grid.toRows)
private def box239_gram109_run0 : Option (Grid 12) := box239_gram109_run0Rows.map Grid.ofRows
private theorem box239_gram109_run0_eq : (box239_gram108_left.bind (run (encodedSigns sides) 32 0x403143a6819573a4715491737082873164317540731043a673a47154708263818731753164314031731043a6819573a47154708287317531643143a673a46381a731643175909083a163915381538053a1434351503173106310)) = box239_gram109_run0 := by decide +kernel

private def box239_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram109_run0.bind (run (encodedSigns sides) 13 0x403143a6819573a4715491737082873164317540731043a673a4))).map Grid.toRows)
private def box239_gram109_run32 : Option (Grid 12) := box239_gram109_run32Rows.map Grid.ofRows
private theorem box239_gram109_run32_eq : (box239_gram109_run0.bind (run (encodedSigns sides) 13 0x403143a6819573a4715491737082873164317540731043a673a4)) = box239_gram109_run32 := by decide +kernel

private theorem box239_gram109_run : box239_gram108_left.bind (run (encodedSigns sides) 45 0x403143a6819573a4715491737082873164317540731043a673a47154708263818731753164314031731043a6819573a47154708287317531643143a673a46381a731643175909083a163915381538053a1434351503173106310) = box239_gram109_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0x403143a6819573a4715491737082873164317540731043a673a47154708263818731753164314031731043a6819573a47154708287317531643143a673a46381a731643175909083a163915381538053a1434351503173106310 box239_gram109_run0_eq (box239_gram109_run32_eq)

private def box239_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram109_run32 0 0 3 5 (-87209322779825) false).map Grid.toRows)
private def box239_gram109_left : Option (Grid 12) := box239_gram109_leftRows.map Grid.ofRows
private theorem box239_gram109_left_eq : splitChild? (encodedSigns sides) box239_gram109_run32 0 0 3 5 (-87209322779825) false = box239_gram109_left := by decide +kernel

private def box239_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram109_run32 0 0 3 5 (-87209322779825) true).map Grid.toRows)
private def box239_gram109_right : Option (Grid 12) := box239_gram109_rightRows.map Grid.ofRows
private theorem box239_gram109_right_eq : splitChild? (encodedSigns sides) box239_gram109_run32 0 0 3 5 (-87209322779825) true = box239_gram109_right := by decide +kernel

private def box239_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram109_left.bind (run (encodedSigns sides) 29 0x74a3a793a953731097baa5747154a793a95370828731759075407310a5747154a793708287317590754081959083a95398539153805350317310))).map Grid.toRows)
private def box239_gram110_run0 : Option (Grid 12) := box239_gram110_run0Rows.map Grid.ofRows
private theorem box239_gram110_run0_eq : (box239_gram109_left.bind (run (encodedSigns sides) 29 0x74a3a793a953731097baa5747154a793a95370828731759075407310a5747154a793708287317590754081959083a95398539153805350317310)) = box239_gram110_run0 := by decide +kernel

private theorem box239_gram110_run : box239_gram109_left.bind (run (encodedSigns sides) 29 0x74a3a793a953731097baa5747154a793a95370828731759075407310a5747154a793708287317590754081959083a95398539153805350317310) = box239_gram110_run0 :=
  box239_gram110_run0_eq

def box239_gram110 : Tree 12 := .close 29 0x74a3a793a953731097baa5747154a793a95370828731759075407310a5747154a793708287317590754081959083a95398539153805350317310
private theorem box239_gram110_checked : box239_gram110.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram109_left = true :=
  Tree.checkToFrom_close_eq box239_gram110_run (by decide +kernel)

private def box239_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram109_right.bind (run (encodedSigns sides) 24 0x543143703170715470828731753140317540731043a6819573a471549853915380537082435187317531643150317540))).map Grid.toRows)
private def box239_gram111_run0 : Option (Grid 12) := box239_gram111_run0Rows.map Grid.ofRows
private theorem box239_gram111_run0_eq : (box239_gram109_right.bind (run (encodedSigns sides) 24 0x543143703170715470828731753140317540731043a6819573a471549853915380537082435187317531643150317540)) = box239_gram111_run0 := by decide +kernel

private theorem box239_gram111_run : box239_gram109_right.bind (run (encodedSigns sides) 24 0x543143703170715470828731753140317540731043a6819573a471549853915380537082435187317531643150317540) = box239_gram111_run0 :=
  box239_gram111_run0_eq

def box239_gram111 : Tree 12 := .close 24 0x543143703170715470828731753140317540731043a6819573a471549853915380537082435187317531643150317540
private theorem box239_gram111_checked : box239_gram111.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram109_right = true :=
  Tree.checkToFrom_close_eq box239_gram111_run (by decide +kernel)

def box239_gram109 : Tree 12 := .split 45 0x403143a6819573a4715491737082873164317540731043a673a47154708263818731753164314031731043a6819573a47154708287317531643143a673a46381a731643175909083a163915381538053a1434351503173106310 3 5 (-87209322779825) box239_gram110 box239_gram111
private theorem box239_gram109_checked : box239_gram109.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram108_left = true :=
  Tree.checkToFrom_split_eq box239_gram109_run box239_gram109_left_eq box239_gram109_right_eq box239_gram110_checked box239_gram111_checked

private def box239_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram108_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a4715470627631643175907540731070627631403171949450731043a673a47194706276316531643160314031a7509450731043a67154638164314031759073a4908391538153a053805363814351a731503173106310))).map Grid.toRows)
private def box239_gram112_run0 : Option (Grid 12) := box239_gram112_run0Rows.map Grid.ofRows
private theorem box239_gram112_run0_eq : (box239_gram108_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a4715470627631643175907540731070627631403171949450731043a673a47194706276316531643160314031a7509450731043a67154638164314031759073a4908391538153a053805363814351a731503173106310)) = box239_gram112_run0 := by decide +kernel

private def box239_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram112_run0.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a471547062763164317590754073107062763140317194))).map Grid.toRows)
private def box239_gram112_run32 : Option (Grid 12) := box239_gram112_run32Rows.map Grid.ofRows
private theorem box239_gram112_run32_eq : (box239_gram112_run0.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a471547062763164317590754073107062763140317194)) = box239_gram112_run32 := by decide +kernel

private def box239_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram112_run32.bind (run (encodedSigns sides) 14 0x71547062763175907540731071547062763175907540731071547062))).map Grid.toRows)
private def box239_gram112_run64 : Option (Grid 12) := box239_gram112_run64Rows.map Grid.ofRows
private theorem box239_gram112_run64_eq : (box239_gram112_run32.bind (run (encodedSigns sides) 14 0x71547062763175907540731071547062763175907540731071547062)) = box239_gram112_run64 := by decide +kernel

private theorem box239_gram112_run : box239_gram108_right.bind (run (encodedSigns sides) 78 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a4715470627631643175907540731070627631403171949450731043a673a47194706276316531643160314031a7509450731043a67154638164314031759073a4908391538153a053805363814351a731503173106310) = box239_gram112_run64 :=
  run_from_eq (encodedSigns sides) 32 46 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a4715470627631643175907540731070627631403171949450731043a673a47194706276316531643160314031a7509450731043a67154638164314031759073a4908391538153a053805363814351a731503173106310 box239_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 14 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a471547062763164317590754073107062763140317194 box239_gram112_run32_eq (box239_gram112_run64_eq))

private def box239_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram112_run64 0 0 3 5 (-87209322779825) false).map Grid.toRows)
private def box239_gram112_left : Option (Grid 12) := box239_gram112_leftRows.map Grid.ofRows
private theorem box239_gram112_left_eq : splitChild? (encodedSigns sides) box239_gram112_run64 0 0 3 5 (-87209322779825) false = box239_gram112_left := by decide +kernel

private def box239_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram112_run64 0 0 3 5 (-87209322779825) true).map Grid.toRows)
private def box239_gram112_right : Option (Grid 12) := box239_gram112_rightRows.map Grid.ofRows
private theorem box239_gram112_right_eq : splitChild? (encodedSigns sides) box239_gram112_run64 0 0 3 5 (-87209322779825) true = box239_gram112_right := by decide +kernel

private def box239_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram112_left.bind (run (encodedSigns sides) 32 0x75417590713097ba73bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310))).map Grid.toRows)
private def box239_gram113_run0 : Option (Grid 12) := box239_gram113_run0Rows.map Grid.ofRows
private theorem box239_gram113_run0_eq : (box239_gram112_left.bind (run (encodedSigns sides) 32 0x75417590713097ba73bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310)) = box239_gram113_run0 := by decide +kernel

private def box239_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram113_run0.bind (run (encodedSigns sides) 11 0x75417590713097ba73bab3a9a9b77154a793a9537082))).map Grid.toRows)
private def box239_gram113_run32 : Option (Grid 12) := box239_gram113_run32Rows.map Grid.ofRows
private theorem box239_gram113_run32_eq : (box239_gram113_run0.bind (run (encodedSigns sides) 11 0x75417590713097ba73bab3a9a9b77154a793a9537082)) = box239_gram113_run32 := by decide +kernel

private theorem box239_gram113_run : box239_gram112_left.bind (run (encodedSigns sides) 43 0x75417590713097ba73bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310) = box239_gram113_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0x75417590713097ba73bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310 box239_gram113_run0_eq (box239_gram113_run32_eq)

def box239_gram113 : Tree 12 := .close 43 0x75417590713097ba73bab3a9a9b77154a793a953708275909750754073104097a5747154a7938793a95370824031759094507540731073a4a5747154a79387939083a953985380537062435176315031759075407310
private theorem box239_gram113_checked : box239_gram113.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram112_left = true :=
  Tree.checkToFrom_close_eq box239_gram113_run (by decide +kernel)

private def box239_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram112_right.bind (run (encodedSigns sides) 9 0x7341713073107082873173a4815380534351))).map Grid.toRows)
private def box239_gram114_run0 : Option (Grid 12) := box239_gram114_run0Rows.map Grid.ofRows
private theorem box239_gram114_run0_eq : (box239_gram112_right.bind (run (encodedSigns sides) 9 0x7341713073107082873173a4815380534351)) = box239_gram114_run0 := by decide +kernel

private theorem box239_gram114_run : box239_gram112_right.bind (run (encodedSigns sides) 9 0x7341713073107082873173a4815380534351) = box239_gram114_run0 :=
  box239_gram114_run0_eq

def box239_gram114 : Tree 12 := .close 9 0x7341713073107082873173a4815380534351
private theorem box239_gram114_checked : box239_gram114.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram112_right = true :=
  Tree.checkToFrom_close_eq box239_gram114_run (by decide +kernel)

def box239_gram112 : Tree 12 := .split 78 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631403175907540731073a4a56471547062763175907540731043a673a4715470627631643175907540731070627631403171949450731043a673a47194706276316531643160314031a7509450731043a67154638164314031759073a4908391538153a053805363814351a731503173106310 3 5 (-87209322779825) box239_gram113 box239_gram114
private theorem box239_gram112_checked : box239_gram112.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram108_right = true :=
  Tree.checkToFrom_split_eq box239_gram112_run box239_gram112_left_eq box239_gram112_right_eq box239_gram113_checked box239_gram114_checked

def box239_gram108 : Tree 12 := .split 3 0x918398538153 1 3 (81772310477753) box239_gram109 box239_gram112
private theorem box239_gram108_checked : box239_gram108.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram107_left = true :=
  Tree.checkToFrom_split_eq box239_gram108_run box239_gram108_left_eq box239_gram108_right_eq box239_gram109_checked box239_gram112_checked

private def box239_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram107_right.bind (run (encodedSigns sides) 15 0x43a673a46381a731643143a673a464317590a750739491838153a0534351))).map Grid.toRows)
private def box239_gram115_run0 : Option (Grid 12) := box239_gram115_run0Rows.map Grid.ofRows
private theorem box239_gram115_run0_eq : (box239_gram107_right.bind (run (encodedSigns sides) 15 0x43a673a46381a731643143a673a464317590a750739491838153a0534351)) = box239_gram115_run0 := by decide +kernel

private theorem box239_gram115_run : box239_gram107_right.bind (run (encodedSigns sides) 15 0x43a673a46381a731643143a673a464317590a750739491838153a0534351) = box239_gram115_run0 :=
  box239_gram115_run0_eq

private def box239_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram115_run0 0 0 1 3 (81772310477753) false).map Grid.toRows)
private def box239_gram115_left : Option (Grid 12) := box239_gram115_leftRows.map Grid.ofRows
private theorem box239_gram115_left_eq : splitChild? (encodedSigns sides) box239_gram115_run0 0 0 1 3 (81772310477753) false = box239_gram115_left := by decide +kernel

private def box239_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram115_run0 0 0 1 3 (81772310477753) true).map Grid.toRows)
private def box239_gram115_right : Option (Grid 12) := box239_gram115_rightRows.map Grid.ofRows
private theorem box239_gram115_right_eq : splitChild? (encodedSigns sides) box239_gram115_run0 0 0 1 3 (81772310477753) true = box239_gram115_right := by decide +kernel

private def box239_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram115_left.bind (run (encodedSigns sides) 32 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a473947154915380534351a7317531643150316310))).map Grid.toRows)
private def box239_gram116_run0 : Option (Grid 12) := box239_gram116_run0Rows.map Grid.ofRows
private theorem box239_gram116_run0_eq : (box239_gram115_left.bind (run (encodedSigns sides) 32 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a473947154915380534351a7317531643150316310)) = box239_gram116_run0 := by decide +kernel

private def box239_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram116_run0.bind (run (encodedSigns sides) 1 0x90a7))).map Grid.toRows)
private def box239_gram116_run32 : Option (Grid 12) := box239_gram116_run32Rows.map Grid.ofRows
private theorem box239_gram116_run32_eq : (box239_gram116_run0.bind (run (encodedSigns sides) 1 0x90a7)) = box239_gram116_run32 := by decide +kernel

private theorem box239_gram116_run : box239_gram115_left.bind (run (encodedSigns sides) 33 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a473947154915380534351a7317531643150316310) = box239_gram116_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a473947154915380534351a7317531643150316310 box239_gram116_run0_eq (box239_gram116_run32_eq)

def box239_gram116 : Tree 12 := .close 33 0x90a7a9b6a7b696839083a95398538053a643a0437082867253415041a731873176316431403143a6819573a463a473947154915380534351a7317531643150316310
private theorem box239_gram116_checked : box239_gram116.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram115_left = true :=
  Tree.checkToFrom_close_eq box239_gram116_run (by decide +kernel)

private def box239_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram115_right.bind (run (encodedSigns sides) 25 0x73417130731043a673a471547082873175316431759043a673a47154879390838153805363814351a7317531643150316310))).map Grid.toRows)
private def box239_gram117_run0 : Option (Grid 12) := box239_gram117_run0Rows.map Grid.ofRows
private theorem box239_gram117_run0_eq : (box239_gram115_right.bind (run (encodedSigns sides) 25 0x73417130731043a673a471547082873175316431759043a673a47154879390838153805363814351a7317531643150316310)) = box239_gram117_run0 := by decide +kernel

private theorem box239_gram117_run : box239_gram115_right.bind (run (encodedSigns sides) 25 0x73417130731043a673a471547082873175316431759043a673a47154879390838153805363814351a7317531643150316310) = box239_gram117_run0 :=
  box239_gram117_run0_eq

def box239_gram117 : Tree 12 := .close 25 0x73417130731043a673a471547082873175316431759043a673a47154879390838153805363814351a7317531643150316310
private theorem box239_gram117_checked : box239_gram117.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram115_right = true :=
  Tree.checkToFrom_close_eq box239_gram117_run (by decide +kernel)

def box239_gram115 : Tree 12 := .split 15 0x43a673a46381a731643143a673a464317590a750739491838153a0534351 1 3 (81772310477753) box239_gram116 box239_gram117
private theorem box239_gram115_checked : box239_gram115.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram107_right = true :=
  Tree.checkToFrom_split_eq box239_gram115_run box239_gram115_left_eq box239_gram115_right_eq box239_gram116_checked box239_gram117_checked

def box239_gram107 : Tree 12 := .split 7 0x6310a98560838053631080955031 3 5 (-81956954867581) box239_gram108 box239_gram115
private theorem box239_gram107_checked : box239_gram107.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram106_left = true :=
  Tree.checkToFrom_split_eq box239_gram107_run box239_gram107_left_eq box239_gram107_right_eq box239_gram108_checked box239_gram115_checked

private def box239_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram106_right.bind (run (encodedSigns sides) 12 0x43a66381a1868163a731863163108095a985602121307310))).map Grid.toRows)
private def box239_gram118_run0 : Option (Grid 12) := box239_gram118_run0Rows.map Grid.ofRows
private theorem box239_gram118_run0_eq : (box239_gram106_right.bind (run (encodedSigns sides) 12 0x43a66381a1868163a731863163108095a985602121307310)) = box239_gram118_run0 := by decide +kernel

private theorem box239_gram118_run : box239_gram106_right.bind (run (encodedSigns sides) 12 0x43a66381a1868163a731863163108095a985602121307310) = box239_gram118_run0 :=
  box239_gram118_run0_eq

private def box239_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram118_run0 0 0 3 5 (-81956954867581) false).map Grid.toRows)
private def box239_gram118_left : Option (Grid 12) := box239_gram118_leftRows.map Grid.ofRows
private theorem box239_gram118_left_eq : splitChild? (encodedSigns sides) box239_gram118_run0 0 0 3 5 (-81956954867581) false = box239_gram118_left := by decide +kernel

private def box239_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram118_run0 0 0 3 5 (-81956954867581) true).map Grid.toRows)
private def box239_gram118_right : Option (Grid 12) := box239_gram118_rightRows.map Grid.ofRows
private theorem box239_gram118_right_eq : splitChild? (encodedSigns sides) box239_gram118_run0 0 0 3 5 (-81956954867581) true = box239_gram118_right := by decide +kernel

private def box239_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram118_left.bind (run (encodedSigns sides) 19 0x731071a4a75075405061a0314031759065a873a4a8936083a9539853a153a053805343516531))).map Grid.toRows)
private def box239_gram119_run0 : Option (Grid 12) := box239_gram119_run0Rows.map Grid.ofRows
private theorem box239_gram119_run0_eq : (box239_gram118_left.bind (run (encodedSigns sides) 19 0x731071a4a75075405061a0314031759065a873a4a8936083a9539853a153a053805343516531)) = box239_gram119_run0 := by decide +kernel

private theorem box239_gram119_run : box239_gram118_left.bind (run (encodedSigns sides) 19 0x731071a4a75075405061a0314031759065a873a4a8936083a9539853a153a053805343516531) = box239_gram119_run0 :=
  box239_gram119_run0_eq

private def box239_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram119_run0 0 0 1 3 (102707924370796) false).map Grid.toRows)
private def box239_gram119_left : Option (Grid 12) := box239_gram119_leftRows.map Grid.ofRows
private theorem box239_gram119_left_eq : splitChild? (encodedSigns sides) box239_gram119_run0 0 0 1 3 (102707924370796) false = box239_gram119_left := by decide +kernel

private def box239_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram119_run0 0 0 1 3 (102707924370796) true).map Grid.toRows)
private def box239_gram119_right : Option (Grid 12) := box239_gram119_rightRows.map Grid.ofRows
private theorem box239_gram119_right_eq : splitChild? (encodedSigns sides) box239_gram119_run0 0 0 1 3 (102707924370796) true = box239_gram119_right := by decide +kernel

private def box239_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram119_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a47154658370627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310))).map Grid.toRows)
private def box239_gram120_run0 : Option (Grid 12) := box239_gram120_run0Rows.map Grid.ofRows
private theorem box239_gram120_run0_eq : (box239_gram119_left.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a47154658370627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310)) = box239_gram120_run0 := by decide +kernel

private def box239_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram120_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a471546583))).map Grid.toRows)
private def box239_gram120_run32 : Option (Grid 12) := box239_gram120_run32Rows.map Grid.ofRows
private theorem box239_gram120_run32_eq : (box239_gram120_run0.bind (run (encodedSigns sides) 32 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a471546583)) = box239_gram120_run32 := by decide +kernel

private def box239_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram120_run32.bind (run (encodedSigns sides) 16 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631))).map Grid.toRows)
private def box239_gram120_run64 : Option (Grid 12) := box239_gram120_run64Rows.map Grid.ofRows
private theorem box239_gram120_run64_eq : (box239_gram120_run32.bind (run (encodedSigns sides) 16 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631)) = box239_gram120_run64 := by decide +kernel

private theorem box239_gram120_run : box239_gram119_left.bind (run (encodedSigns sides) 80 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a47154658370627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310) = box239_gram120_run64 :=
  run_from_eq (encodedSigns sides) 32 48 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a47154658370627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310 box239_gram120_run0_eq (run_from_eq (encodedSigns sides) 32 16 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a471546583 box239_gram120_run32_eq (box239_gram120_run64_eq))

def box239_gram120 : Tree 12 := .close 80 0xa754a793a593a973a953759097507540731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470625061a73176314031759075407310409773a47154658370627631759094507540731043a671a470626381506176314031a7507540a18673a4a5646583908381638053764350616451435186316531a031603140316310
private theorem box239_gram120_checked : box239_gram120.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram119_left = true :=
  Tree.checkToFrom_close_eq box239_gram120_run (by decide +kernel)

private def box239_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram119_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box239_gram121_run0 : Option (Grid 12) := box239_gram121_run0Rows.map Grid.ofRows
private theorem box239_gram121_run0_eq : (box239_gram119_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box239_gram121_run0 := by decide +kernel

private theorem box239_gram121_run : box239_gram119_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box239_gram121_run0 :=
  box239_gram121_run0_eq

def box239_gram121 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box239_gram121_checked : box239_gram121.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram119_right = true :=
  Tree.checkToFrom_close_eq box239_gram121_run (by decide +kernel)

def box239_gram119 : Tree 12 := .split 19 0x731071a4a75075405061a0314031759065a873a4a8936083a9539853a153a053805343516531 1 3 (102707924370796) box239_gram120 box239_gram121
private theorem box239_gram119_checked : box239_gram119.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram118_left = true :=
  Tree.checkToFrom_split_eq box239_gram119_run box239_gram119_left_eq box239_gram119_right_eq box239_gram120_checked box239_gram121_checked

private theorem box239_gram122_run : box239_gram118_right.bind (run (encodedSigns sides) 0 0x0) = box239_gram118_right :=
  run_from_zero (encodedSigns sides) 0 box239_gram118_right

private def box239_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram118_right 0 0 1 3 (102707924370796) false).map Grid.toRows)
private def box239_gram122_left : Option (Grid 12) := box239_gram122_leftRows.map Grid.ofRows
private theorem box239_gram122_left_eq : splitChild? (encodedSigns sides) box239_gram118_right 0 0 1 3 (102707924370796) false = box239_gram122_left := by decide +kernel

private def box239_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box239_gram118_right 0 0 1 3 (102707924370796) true).map Grid.toRows)
private def box239_gram122_right : Option (Grid 12) := box239_gram122_rightRows.map Grid.ofRows
private theorem box239_gram122_right_eq : splitChild? (encodedSigns sides) box239_gram118_right 0 0 1 3 (102707924370796) true = box239_gram122_right := by decide +kernel

private def box239_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram122_left.bind (run (encodedSigns sides) 27 0x73417130731073a4a793a95370627631a56476437350754043a673a47062763164314031759043a673a4645143516531603150316310))).map Grid.toRows)
private def box239_gram123_run0 : Option (Grid 12) := box239_gram123_run0Rows.map Grid.ofRows
private theorem box239_gram123_run0_eq : (box239_gram122_left.bind (run (encodedSigns sides) 27 0x73417130731073a4a793a95370627631a56476437350754043a673a47062763164314031759043a673a4645143516531603150316310)) = box239_gram123_run0 := by decide +kernel

private theorem box239_gram123_run : box239_gram122_left.bind (run (encodedSigns sides) 27 0x73417130731073a4a793a95370627631a56476437350754043a673a47062763164314031759043a673a4645143516531603150316310) = box239_gram123_run0 :=
  box239_gram123_run0_eq

def box239_gram123 : Tree 12 := .close 27 0x73417130731073a4a793a95370627631a56476437350754043a673a47062763164314031759043a673a4645143516531603150316310
private theorem box239_gram123_checked : box239_gram123.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram122_left = true :=
  Tree.checkToFrom_close_eq box239_gram123_run (by decide +kernel)

private def box239_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram122_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310))).map Grid.toRows)
private def box239_gram124_run0 : Option (Grid 12) := box239_gram124_run0Rows.map Grid.ofRows
private theorem box239_gram124_run0_eq : (box239_gram122_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310)) = box239_gram124_run0 := by decide +kernel

private theorem box239_gram124_run : box239_gram122_right.bind (run (encodedSigns sides) 6 0x321032862186816386316310) = box239_gram124_run0 :=
  box239_gram124_run0_eq

def box239_gram124 : Tree 12 := .close 6 0x321032862186816386316310
private theorem box239_gram124_checked : box239_gram124.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram122_right = true :=
  Tree.checkToFrom_close_eq box239_gram124_run (by decide +kernel)

def box239_gram122 : Tree 12 := .split 0 0x0 1 3 (102707924370796) box239_gram123 box239_gram124
private theorem box239_gram122_checked : box239_gram122.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram118_right = true :=
  Tree.checkToFrom_split_eq box239_gram122_run box239_gram122_left_eq box239_gram122_right_eq box239_gram123_checked box239_gram124_checked

def box239_gram118 : Tree 12 := .split 12 0x43a66381a1868163a731863163108095a985602121307310 3 5 (-81956954867581) box239_gram119 box239_gram122
private theorem box239_gram118_checked : box239_gram118.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram106_right = true :=
  Tree.checkToFrom_split_eq box239_gram118_run box239_gram118_left_eq box239_gram118_right_eq box239_gram119_checked box239_gram122_checked

def box239_gram106 : Tree 12 := .split 1 0x9853 1 3 (92240117424275) box239_gram107 box239_gram118
theorem box239_gram106_checked : box239_gram106.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram92_right = true :=
  Tree.checkToFrom_split_eq box239_gram106_run box239_gram106_left_eq box239_gram106_right_eq box239_gram107_checked box239_gram118_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
