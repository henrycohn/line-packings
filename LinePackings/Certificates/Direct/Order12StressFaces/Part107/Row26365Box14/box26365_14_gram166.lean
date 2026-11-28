module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_14_gram166_run : box26365_14_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram0_right

private def box26365_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram0_right 0 0 2 4 (-106642607004708) false).map Grid.toRows)
private def box26365_14_gram166_left : Option (Grid 12) := box26365_14_gram166_leftRows.map Grid.ofRows
private theorem box26365_14_gram166_left_eq : splitChild? row26365Orientation.signs box26365_14_gram0_right 0 0 2 4 (-106642607004708) false = box26365_14_gram166_left := by decide +kernel

private def box26365_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram0_right 0 0 2 4 (-106642607004708) true).map Grid.toRows)
private def box26365_14_gram166_right : Option (Grid 12) := box26365_14_gram166_rightRows.map Grid.ofRows
private theorem box26365_14_gram166_right_eq : splitChild? row26365Orientation.signs box26365_14_gram0_right 0 0 2 4 (-106642607004708) true = box26365_14_gram166_right := by decide +kernel

private def box26365_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram166_left.bind (run row26365Orientation.signs 9 0x924090418043904284329132423132402140))).map Grid.toRows)
private def box26365_14_gram167_run0 : Option (Grid 12) := box26365_14_gram167_run0Rows.map Grid.ofRows
private theorem box26365_14_gram167_run0_eq : (box26365_14_gram166_left.bind (run row26365Orientation.signs 9 0x924090418043904284329132423132402140)) = box26365_14_gram167_run0 := by decide +kernel

private theorem box26365_14_gram167_run : box26365_14_gram166_left.bind (run row26365Orientation.signs 9 0x924090418043904284329132423132402140) = box26365_14_gram167_run0 :=
  box26365_14_gram167_run0_eq

private def box26365_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram167_run0 0 0 2 9 (-79515037911074) false).map Grid.toRows)
private def box26365_14_gram167_left : Option (Grid 12) := box26365_14_gram167_leftRows.map Grid.ofRows
private theorem box26365_14_gram167_left_eq : splitChild? row26365Orientation.signs box26365_14_gram167_run0 0 0 2 9 (-79515037911074) false = box26365_14_gram167_left := by decide +kernel

private def box26365_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram167_run0 0 0 2 9 (-79515037911074) true).map Grid.toRows)
private def box26365_14_gram167_right : Option (Grid 12) := box26365_14_gram167_rightRows.map Grid.ofRows
private theorem box26365_14_gram167_right_eq : splitChild? row26365Orientation.signs box26365_14_gram167_run0 0 0 2 9 (-79515037911074) true = box26365_14_gram167_right := by decide +kernel

private theorem box26365_14_gram168_run : box26365_14_gram167_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram167_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram167_left

private def box26365_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram167_left 0 0 2 4 (-136631600070859) false).map Grid.toRows)
private def box26365_14_gram168_left : Option (Grid 12) := box26365_14_gram168_leftRows.map Grid.ofRows
private theorem box26365_14_gram168_left_eq : splitChild? row26365Orientation.signs box26365_14_gram167_left 0 0 2 4 (-136631600070859) false = box26365_14_gram168_left := by decide +kernel

private def box26365_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram167_left 0 0 2 4 (-136631600070859) true).map Grid.toRows)
private def box26365_14_gram168_right : Option (Grid 12) := box26365_14_gram168_rightRows.map Grid.ofRows
private theorem box26365_14_gram168_right_eq : splitChild? row26365Orientation.signs box26365_14_gram167_left 0 0 2 4 (-136631600070859) true = box26365_14_gram168_right := by decide +kernel

private def box26365_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram168_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram169_run0 : Option (Grid 12) := box26365_14_gram169_run0Rows.map Grid.ofRows
private theorem box26365_14_gram169_run0_eq : (box26365_14_gram168_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram169_run0 := by decide +kernel

private theorem box26365_14_gram169_run : box26365_14_gram168_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram169_run0 :=
  box26365_14_gram169_run0_eq

def box26365_14_gram169 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram169_checked : box26365_14_gram169.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram169_run (by decide +kernel)

private theorem box26365_14_gram170_run : box26365_14_gram168_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram168_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram168_right

private def box26365_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram168_right 0 0 2 9 (-99284464955841) false).map Grid.toRows)
private def box26365_14_gram170_left : Option (Grid 12) := box26365_14_gram170_leftRows.map Grid.ofRows
private theorem box26365_14_gram170_left_eq : splitChild? row26365Orientation.signs box26365_14_gram168_right 0 0 2 9 (-99284464955841) false = box26365_14_gram170_left := by decide +kernel

private def box26365_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram168_right 0 0 2 9 (-99284464955841) true).map Grid.toRows)
private def box26365_14_gram170_right : Option (Grid 12) := box26365_14_gram170_rightRows.map Grid.ofRows
private theorem box26365_14_gram170_right_eq : splitChild? row26365Orientation.signs box26365_14_gram168_right 0 0 2 9 (-99284464955841) true = box26365_14_gram170_right := by decide +kernel

private def box26365_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram170_left.bind (run row26365Orientation.signs 4 0xa165654363949642))).map Grid.toRows)
private def box26365_14_gram171_run0 : Option (Grid 12) := box26365_14_gram171_run0Rows.map Grid.ofRows
private theorem box26365_14_gram171_run0_eq : (box26365_14_gram170_left.bind (run row26365Orientation.signs 4 0xa165654363949642)) = box26365_14_gram171_run0 := by decide +kernel

private theorem box26365_14_gram171_run : box26365_14_gram170_left.bind (run row26365Orientation.signs 4 0xa165654363949642) = box26365_14_gram171_run0 :=
  box26365_14_gram171_run0_eq

private def box26365_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram171_run0 0 0 2 4 (-121637103537784) false).map Grid.toRows)
private def box26365_14_gram171_left : Option (Grid 12) := box26365_14_gram171_leftRows.map Grid.ofRows
private theorem box26365_14_gram171_left_eq : splitChild? row26365Orientation.signs box26365_14_gram171_run0 0 0 2 4 (-121637103537784) false = box26365_14_gram171_left := by decide +kernel

private def box26365_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram171_run0 0 0 2 4 (-121637103537784) true).map Grid.toRows)
private def box26365_14_gram171_right : Option (Grid 12) := box26365_14_gram171_rightRows.map Grid.ofRows
private theorem box26365_14_gram171_right_eq : splitChild? row26365Orientation.signs box26365_14_gram171_run0 0 0 2 4 (-121637103537784) true = box26365_14_gram171_right := by decide +kernel

private def box26365_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram171_left.bind (run row26365Orientation.signs 32 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821a321a386a186a251a821a186a251a821a186a951a251a821a186a16565935293a251a821934063409140a1866394219460945293964290426042a82132402140))).map Grid.toRows)
private def box26365_14_gram172_run0 : Option (Grid 12) := box26365_14_gram172_run0Rows.map Grid.ofRows
private theorem box26365_14_gram172_run0_eq : (box26365_14_gram171_left.bind (run row26365Orientation.signs 32 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821a321a386a186a251a821a186a251a821a186a951a251a821a186a16565935293a251a821934063409140a1866394219460945293964290426042a82132402140)) = box26365_14_gram172_run0 := by decide +kernel

private def box26365_14_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram172_run0.bind (run row26365Orientation.signs 32 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821))).map Grid.toRows)
private def box26365_14_gram172_run32 : Option (Grid 12) := box26365_14_gram172_run32Rows.map Grid.ofRows
private theorem box26365_14_gram172_run32_eq : (box26365_14_gram172_run0.bind (run row26365Orientation.signs 32 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821)) = box26365_14_gram172_run32 := by decide +kernel

private def box26365_14_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram172_run32.bind (run row26365Orientation.signs 1 0xa195))).map Grid.toRows)
private def box26365_14_gram172_run64 : Option (Grid 12) := box26365_14_gram172_run64Rows.map Grid.ofRows
private theorem box26365_14_gram172_run64_eq : (box26365_14_gram172_run32.bind (run row26365Orientation.signs 1 0xa195)) = box26365_14_gram172_run64 := by decide +kernel

private theorem box26365_14_gram172_run : box26365_14_gram171_left.bind (run row26365Orientation.signs 65 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821a321a386a186a251a821a186a251a821a186a951a251a821a186a16565935293a251a821934063409140a1866394219460945293964290426042a82132402140) = box26365_14_gram172_run64 :=
  run_from_eq row26365Orientation.signs 32 33 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821a321a386a186a251a821a186a251a821a186a951a251a821a186a16565935293a251a821934063409140a1866394219460945293964290426042a82132402140 box26365_14_gram172_run0_eq (run_from_eq row26365Orientation.signs 32 1 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821 box26365_14_gram172_run32_eq (box26365_14_gram172_run64_eq))

def box26365_14_gram172 : Tree 12 := .close 65 0xa195a962a261a951a251a18691a5a195a962a951a251a821a297a186a195a953a962a251a821a321a297a386a186a195a962a251a821a186a195a953a962a251a821a321a386a186a251a821a186a251a821a186a951a251a821a186a16565935293a251a821934063409140a1866394219460945293964290426042a82132402140
private theorem box26365_14_gram172_checked : box26365_14_gram172.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram171_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram172_run (by decide +kernel)

private def box26365_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram171_right.bind (run row26365Orientation.signs 6 0x7096a2647692609296429042))).map Grid.toRows)
private def box26365_14_gram173_run0 : Option (Grid 12) := box26365_14_gram173_run0Rows.map Grid.ofRows
private theorem box26365_14_gram173_run0_eq : (box26365_14_gram171_right.bind (run row26365Orientation.signs 6 0x7096a2647692609296429042)) = box26365_14_gram173_run0 := by decide +kernel

private theorem box26365_14_gram173_run : box26365_14_gram171_right.bind (run row26365Orientation.signs 6 0x7096a2647692609296429042) = box26365_14_gram173_run0 :=
  box26365_14_gram173_run0_eq

private def box26365_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram173_run0 0 0 2 9 (-109169178478225) false).map Grid.toRows)
private def box26365_14_gram173_left : Option (Grid 12) := box26365_14_gram173_leftRows.map Grid.ofRows
private theorem box26365_14_gram173_left_eq : splitChild? row26365Orientation.signs box26365_14_gram173_run0 0 0 2 9 (-109169178478225) false = box26365_14_gram173_left := by decide +kernel

private def box26365_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram173_run0 0 0 2 9 (-109169178478225) true).map Grid.toRows)
private def box26365_14_gram173_right : Option (Grid 12) := box26365_14_gram173_rightRows.map Grid.ofRows
private theorem box26365_14_gram173_right_eq : splitChild? row26365Orientation.signs box26365_14_gram173_run0 0 0 2 9 (-109169178478225) true = box26365_14_gram173_right := by decide +kernel

private def box26365_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram173_left.bind (run row26365Orientation.signs 32 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a37632648463a9538143a842a951a251846063406140a386a186a3762194736452936042a8213290634091406140a276a16521946593769274926092907296429042))).map Grid.toRows)
private def box26365_14_gram174_run0 : Option (Grid 12) := box26365_14_gram174_run0Rows.map Grid.ofRows
private theorem box26365_14_gram174_run0_eq : (box26365_14_gram173_left.bind (run row26365Orientation.signs 32 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a37632648463a9538143a842a951a251846063406140a386a186a3762194736452936042a8213290634091406140a276a16521946593769274926092907296429042)) = box26365_14_gram174_run0 := by decide +kernel

private def box26365_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram174_run0.bind (run row26365Orientation.signs 17 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a376))).map Grid.toRows)
private def box26365_14_gram174_run32 : Option (Grid 12) := box26365_14_gram174_run32Rows.map Grid.ofRows
private theorem box26365_14_gram174_run32_eq : (box26365_14_gram174_run0.bind (run row26365Orientation.signs 17 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a376)) = box26365_14_gram174_run32 := by decide +kernel

private theorem box26365_14_gram174_run : box26365_14_gram173_left.bind (run row26365Orientation.signs 49 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a37632648463a9538143a842a951a251846063406140a386a186a3762194736452936042a8213290634091406140a276a16521946593769274926092907296429042) = box26365_14_gram174_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a37632648463a9538143a842a951a251846063406140a386a186a3762194736452936042a8213290634091406140a276a16521946593769274926092907296429042 box26365_14_gram174_run0_eq (box26365_14_gram174_run32_eq)

def box26365_14_gram174 : Tree 12 := .close 49 0xa195a962a251a297a18691a55293a9538143a962a842a2515321a297a386a186a37632648463a9538143a842a951a251846063406140a386a186a3762194736452936042a8213290634091406140a276a16521946593769274926092907296429042
private theorem box26365_14_gram174_checked : box26365_14_gram174.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram173_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram174_run (by decide +kernel)

private def box26365_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram173_right.bind (run row26365Orientation.signs 32 0xa186a1958143a962a251a821a297a186a1958463a9538143a962a842a2515321846063406140a386a186a376529373926042a8216340914061403210a276a165219465937692609296429042))).map Grid.toRows)
private def box26365_14_gram175_run0 : Option (Grid 12) := box26365_14_gram175_run0Rows.map Grid.ofRows
private theorem box26365_14_gram175_run0_eq : (box26365_14_gram173_right.bind (run row26365Orientation.signs 32 0xa186a1958143a962a251a821a297a186a1958463a9538143a962a842a2515321846063406140a386a186a376529373926042a8216340914061403210a276a165219465937692609296429042)) = box26365_14_gram175_run0 := by decide +kernel

private def box26365_14_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram175_run0.bind (run row26365Orientation.signs 6 0xa186a1958143a962a251a821))).map Grid.toRows)
private def box26365_14_gram175_run32 : Option (Grid 12) := box26365_14_gram175_run32Rows.map Grid.ofRows
private theorem box26365_14_gram175_run32_eq : (box26365_14_gram175_run0.bind (run row26365Orientation.signs 6 0xa186a1958143a962a251a821)) = box26365_14_gram175_run32 := by decide +kernel

private theorem box26365_14_gram175_run : box26365_14_gram173_right.bind (run row26365Orientation.signs 38 0xa186a1958143a962a251a821a297a186a1958463a9538143a962a842a2515321846063406140a386a186a376529373926042a8216340914061403210a276a165219465937692609296429042) = box26365_14_gram175_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xa186a1958143a962a251a821a297a186a1958463a9538143a962a842a2515321846063406140a386a186a376529373926042a8216340914061403210a276a165219465937692609296429042 box26365_14_gram175_run0_eq (box26365_14_gram175_run32_eq)

def box26365_14_gram175 : Tree 12 := .close 38 0xa186a1958143a962a251a821a297a186a1958463a9538143a962a842a2515321846063406140a386a186a376529373926042a8216340914061403210a276a165219465937692609296429042
private theorem box26365_14_gram175_checked : box26365_14_gram175.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram173_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram175_run (by decide +kernel)

def box26365_14_gram173 : Tree 12 := .split 6 0x7096a2647692609296429042 2 9 (-109169178478225) box26365_14_gram174 box26365_14_gram175
private theorem box26365_14_gram173_checked : box26365_14_gram173.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram173_run box26365_14_gram173_left_eq box26365_14_gram173_right_eq box26365_14_gram174_checked box26365_14_gram175_checked

def box26365_14_gram171 : Tree 12 := .split 4 0xa165654363949642 2 4 (-121637103537784) box26365_14_gram172 box26365_14_gram173
private theorem box26365_14_gram171_checked : box26365_14_gram171.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram170_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram171_run box26365_14_gram171_left_eq box26365_14_gram171_right_eq box26365_14_gram172_checked box26365_14_gram173_checked

private def box26365_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram170_right.bind (run row26365Orientation.signs 11 0x6140a1656593a2616340609296406394219460929642))).map Grid.toRows)
private def box26365_14_gram176_run0 : Option (Grid 12) := box26365_14_gram176_run0Rows.map Grid.ofRows
private theorem box26365_14_gram176_run0_eq : (box26365_14_gram170_right.bind (run row26365Orientation.signs 11 0x6140a1656593a2616340609296406394219460929642)) = box26365_14_gram176_run0 := by decide +kernel

private theorem box26365_14_gram176_run : box26365_14_gram170_right.bind (run row26365Orientation.signs 11 0x6140a1656593a2616340609296406394219460929642) = box26365_14_gram176_run0 :=
  box26365_14_gram176_run0_eq

private def box26365_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram176_run0 0 0 2 4 (-121637103537784) false).map Grid.toRows)
private def box26365_14_gram176_left : Option (Grid 12) := box26365_14_gram176_leftRows.map Grid.ofRows
private theorem box26365_14_gram176_left_eq : splitChild? row26365Orientation.signs box26365_14_gram176_run0 0 0 2 4 (-121637103537784) false = box26365_14_gram176_left := by decide +kernel

private def box26365_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram176_run0 0 0 2 4 (-121637103537784) true).map Grid.toRows)
private def box26365_14_gram176_right : Option (Grid 12) := box26365_14_gram176_rightRows.map Grid.ofRows
private theorem box26365_14_gram176_right_eq : splitChild? row26365Orientation.signs box26365_14_gram176_run0 0 0 2 4 (-121637103537784) true = box26365_14_gram176_right := by decide +kernel

private def box26365_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram176_left.bind (run row26365Orientation.signs 14 0x91a5a962a25196409140a1865293964293429042a821924032402140))).map Grid.toRows)
private def box26365_14_gram177_run0 : Option (Grid 12) := box26365_14_gram177_run0Rows.map Grid.ofRows
private theorem box26365_14_gram177_run0_eq : (box26365_14_gram176_left.bind (run row26365Orientation.signs 14 0x91a5a962a25196409140a1865293964293429042a821924032402140)) = box26365_14_gram177_run0 := by decide +kernel

private theorem box26365_14_gram177_run : box26365_14_gram176_left.bind (run row26365Orientation.signs 14 0x91a5a962a25196409140a1865293964293429042a821924032402140) = box26365_14_gram177_run0 :=
  box26365_14_gram177_run0_eq

def box26365_14_gram177 : Tree 12 := .close 14 0x91a5a962a25196409140a1865293964293429042a821924032402140
private theorem box26365_14_gram177_checked : box26365_14_gram177.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram176_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram177_run (by decide +kernel)

private def box26365_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram176_right.bind (run row26365Orientation.signs 31 0x86a1a861a821a186a195a9538143a962a8428432a951a251324061403210a386a18652936042a8219140614021403210a1652194a2646593609296429042))).map Grid.toRows)
private def box26365_14_gram178_run0 : Option (Grid 12) := box26365_14_gram178_run0Rows.map Grid.ofRows
private theorem box26365_14_gram178_run0_eq : (box26365_14_gram176_right.bind (run row26365Orientation.signs 31 0x86a1a861a821a186a195a9538143a962a8428432a951a251324061403210a386a18652936042a8219140614021403210a1652194a2646593609296429042)) = box26365_14_gram178_run0 := by decide +kernel

private theorem box26365_14_gram178_run : box26365_14_gram176_right.bind (run row26365Orientation.signs 31 0x86a1a861a821a186a195a9538143a962a8428432a951a251324061403210a386a18652936042a8219140614021403210a1652194a2646593609296429042) = box26365_14_gram178_run0 :=
  box26365_14_gram178_run0_eq

def box26365_14_gram178 : Tree 12 := .close 31 0x86a1a861a821a186a195a9538143a962a8428432a951a251324061403210a386a18652936042a8219140614021403210a1652194a2646593609296429042
private theorem box26365_14_gram178_checked : box26365_14_gram178.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram176_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram178_run (by decide +kernel)

def box26365_14_gram176 : Tree 12 := .split 11 0x6140a1656593a2616340609296406394219460929642 2 4 (-121637103537784) box26365_14_gram177 box26365_14_gram178
private theorem box26365_14_gram176_checked : box26365_14_gram176.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram170_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram176_run box26365_14_gram176_left_eq box26365_14_gram176_right_eq box26365_14_gram177_checked box26365_14_gram178_checked

def box26365_14_gram170 : Tree 12 := .split 0 0x0 2 9 (-99284464955841) box26365_14_gram171 box26365_14_gram176
private theorem box26365_14_gram170_checked : box26365_14_gram170.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram168_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram170_run box26365_14_gram170_left_eq box26365_14_gram170_right_eq box26365_14_gram171_checked box26365_14_gram176_checked

def box26365_14_gram168 : Tree 12 := .split 0 0x0 2 4 (-136631600070859) box26365_14_gram169 box26365_14_gram170
private theorem box26365_14_gram168_checked : box26365_14_gram168.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram167_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram168_run box26365_14_gram168_left_eq box26365_14_gram168_right_eq box26365_14_gram169_checked box26365_14_gram170_checked

private def box26365_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram167_right.bind (run row26365Orientation.signs 32 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a165659352938463a8b2a2519640934063406140a186529360929042a821429096406140a1653294659360929640934063406392609290424290964060929642904242903290))).map Grid.toRows)
private def box26365_14_gram179_run0 : Option (Grid 12) := box26365_14_gram179_run0Rows.map Grid.ofRows
private theorem box26365_14_gram179_run0_eq : (box26365_14_gram167_right.bind (run row26365Orientation.signs 32 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a165659352938463a8b2a2519640934063406140a186529360929042a821429096406140a1653294659360929640934063406392609290424290964060929642904242903290)) = box26365_14_gram179_run0 := by decide +kernel

private def box26365_14_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram179_run0.bind (run row26365Orientation.signs 32 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a16565935293))).map Grid.toRows)
private def box26365_14_gram179_run32 : Option (Grid 12) := box26365_14_gram179_run32Rows.map Grid.ofRows
private theorem box26365_14_gram179_run32_eq : (box26365_14_gram179_run0.bind (run row26365Orientation.signs 32 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a16565935293)) = box26365_14_gram179_run32 := by decide +kernel

private def box26365_14_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram179_run32.bind (run row26365Orientation.signs 32 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186))).map Grid.toRows)
private def box26365_14_gram179_run64 : Option (Grid 12) := box26365_14_gram179_run64Rows.map Grid.ofRows
private theorem box26365_14_gram179_run64_eq : (box26365_14_gram179_run32.bind (run row26365Orientation.signs 32 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186)) = box26365_14_gram179_run64 := by decide +kernel

private def box26365_14_gram179_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram179_run64.bind (run row26365Orientation.signs 8 0x91a5a932a2713210a386a18671a521a5))).map Grid.toRows)
private def box26365_14_gram179_run96 : Option (Grid 12) := box26365_14_gram179_run96Rows.map Grid.ofRows
private theorem box26365_14_gram179_run96_eq : (box26365_14_gram179_run64.bind (run row26365Orientation.signs 8 0x91a5a932a2713210a386a18671a521a5)) = box26365_14_gram179_run96 := by decide +kernel

private theorem box26365_14_gram179_run : box26365_14_gram167_right.bind (run row26365Orientation.signs 104 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a165659352938463a8b2a2519640934063406140a186529360929042a821429096406140a1653294659360929640934063406392609290424290964060929642904242903290) = box26365_14_gram179_run96 :=
  run_from_eq row26365Orientation.signs 32 72 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a165659352938463a8b2a2519640934063406140a186529360929042a821429096406140a1653294659360929640934063406392609290424290964060929642904242903290 box26365_14_gram179_run0_eq (run_from_eq row26365Orientation.signs 32 40 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a16565935293 box26365_14_gram179_run32_eq (run_from_eq row26365Orientation.signs 32 8 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186 box26365_14_gram179_run64_eq (box26365_14_gram179_run96_eq)))

def box26365_14_gram179 : Tree 12 := .close 104 0x91a5a932a2713210a386a18671a521a5a175719475a374a3a293a953a8b2a7627532a32173a9a386a18621a5a165a293a953a8b2a76265a1a321a386a186a293a9538143a8b2a32163406140a386a186a1656593a2938463a953a8b276926092a951a25196406340a386a186a8b26092a2519640634091406140a1868143a8b2749273926092a251a186a165659352938463a8b2a2519640934063406140a186529360929042a821429096406140a1653294659360929640934063406392609290424290964060929642904242903290
private theorem box26365_14_gram179_checked : box26365_14_gram179.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram167_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram179_run (by decide +kernel)

def box26365_14_gram167 : Tree 12 := .split 9 0x924090418043904284329132423132402140 2 9 (-79515037911074) box26365_14_gram168 box26365_14_gram179
private theorem box26365_14_gram167_checked : box26365_14_gram167.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram166_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram167_run box26365_14_gram167_left_eq box26365_14_gram167_right_eq box26365_14_gram168_checked box26365_14_gram179_checked

private theorem box26365_14_gram180_run : box26365_14_gram166_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram166_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram166_right

private def box26365_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram166_right 0 0 2 9 (-73916127129659) false).map Grid.toRows)
private def box26365_14_gram180_left : Option (Grid 12) := box26365_14_gram180_leftRows.map Grid.ofRows
private theorem box26365_14_gram180_left_eq : splitChild? row26365Orientation.signs box26365_14_gram166_right 0 0 2 9 (-73916127129659) false = box26365_14_gram180_left := by decide +kernel

private def box26365_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram166_right 0 0 2 9 (-73916127129659) true).map Grid.toRows)
private def box26365_14_gram180_right : Option (Grid 12) := box26365_14_gram180_rightRows.map Grid.ofRows
private theorem box26365_14_gram180_right_eq : splitChild? row26365Orientation.signs box26365_14_gram166_right 0 0 2 9 (-73916127129659) true = box26365_14_gram180_right := by decide +kernel

private theorem box26365_14_gram181_run : box26365_14_gram180_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram180_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram180_left

private def box26365_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram180_left 0 0 2 4 (-69680062917691) false).map Grid.toRows)
private def box26365_14_gram181_left : Option (Grid 12) := box26365_14_gram181_leftRows.map Grid.ofRows
private theorem box26365_14_gram181_left_eq : splitChild? row26365Orientation.signs box26365_14_gram180_left 0 0 2 4 (-69680062917691) false = box26365_14_gram181_left := by decide +kernel

private def box26365_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram180_left 0 0 2 4 (-69680062917691) true).map Grid.toRows)
private def box26365_14_gram181_right : Option (Grid 12) := box26365_14_gram181_rightRows.map Grid.ofRows
private theorem box26365_14_gram181_right_eq : splitChild? row26365Orientation.signs box26365_14_gram180_left 0 0 2 4 (-69680062917691) true = box26365_14_gram181_right := by decide +kernel

private theorem box26365_14_gram182_run : box26365_14_gram181_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram181_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram181_left

private def box26365_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram181_left 0 0 2 9 (-96485009565134) false).map Grid.toRows)
private def box26365_14_gram182_left : Option (Grid 12) := box26365_14_gram182_leftRows.map Grid.ofRows
private theorem box26365_14_gram182_left_eq : splitChild? row26365Orientation.signs box26365_14_gram181_left 0 0 2 9 (-96485009565134) false = box26365_14_gram182_left := by decide +kernel

private def box26365_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram181_left 0 0 2 9 (-96485009565134) true).map Grid.toRows)
private def box26365_14_gram182_right : Option (Grid 12) := box26365_14_gram182_rightRows.map Grid.ofRows
private theorem box26365_14_gram182_right_eq : splitChild? row26365Orientation.signs box26365_14_gram181_left 0 0 2 9 (-96485009565134) true = box26365_14_gram182_right := by decide +kernel

private def box26365_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram182_left.bind (run row26365Orientation.signs 32 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a9409340634021402130a386a186a165a2846593529321437392709260929072a84284327032a0619640634032407392329063107364907261406310709676927492609296429042))).map Grid.toRows)
private def box26365_14_gram183_run0 : Option (Grid 12) := box26365_14_gram183_run0Rows.map Grid.ofRows
private theorem box26365_14_gram183_run0_eq : (box26365_14_gram182_left.bind (run row26365Orientation.signs 32 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a9409340634021402130a386a186a165a2846593529321437392709260929072a84284327032a0619640634032407392329063107364907261406310709676927492609296429042)) = box26365_14_gram183_run0 := by decide +kernel

private def box26365_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram183_run0.bind (run row26365Orientation.signs 30 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a940934063402140))).map Grid.toRows)
private def box26365_14_gram183_run32 : Option (Grid 12) := box26365_14_gram183_run32Rows.map Grid.ofRows
private theorem box26365_14_gram183_run32_eq : (box26365_14_gram183_run0.bind (run row26365Orientation.signs 30 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a940934063402140)) = box26365_14_gram183_run32 := by decide +kernel

private theorem box26365_14_gram183_run : box26365_14_gram182_left.bind (run row26365Orientation.signs 62 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a9409340634021402130a386a186a165a2846593529321437392709260929072a84284327032a0619640634032407392329063107364907261406310709676927492609296429042) = box26365_14_gram183_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a9409340634021402130a386a186a165a2846593529321437392709260929072a84284327032a0619640634032407392329063107364907261406310709676927492609296429042 box26365_14_gram183_run0_eq (box26365_14_gram183_run32_eq)

def box26365_14_gram183 : Tree 12 := .close 62 0x85bab5a7a79475a3a953a842a742a34285327532843242317321532121307420712042103210a297a386a2935293a953a3215321a9409340634021402130a386a186a165a2846593529321437392709260929072a84284327032a0619640634032407392329063107364907261406310709676927492609296429042
private theorem box26365_14_gram183_checked : box26365_14_gram183.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram182_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram183_run (by decide +kernel)

private def box26365_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram182_right.bind (run row26365Orientation.signs 32 0x52a35293532121303210a29752a3a2935293a953a321532121402130a386a186a165a284659352932143a962a842843263403240321021949132329021606310609296429042))).map Grid.toRows)
private def box26365_14_gram184_run0 : Option (Grid 12) := box26365_14_gram184_run0Rows.map Grid.ofRows
private theorem box26365_14_gram184_run0_eq : (box26365_14_gram182_right.bind (run row26365Orientation.signs 32 0x52a35293532121303210a29752a3a2935293a953a321532121402130a386a186a165a284659352932143a962a842843263403240321021949132329021606310609296429042)) = box26365_14_gram184_run0 := by decide +kernel

private def box26365_14_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram184_run0.bind (run row26365Orientation.signs 3 0x52a352935321))).map Grid.toRows)
private def box26365_14_gram184_run32 : Option (Grid 12) := box26365_14_gram184_run32Rows.map Grid.ofRows
private theorem box26365_14_gram184_run32_eq : (box26365_14_gram184_run0.bind (run row26365Orientation.signs 3 0x52a352935321)) = box26365_14_gram184_run32 := by decide +kernel

private theorem box26365_14_gram184_run : box26365_14_gram182_right.bind (run row26365Orientation.signs 35 0x52a35293532121303210a29752a3a2935293a953a321532121402130a386a186a165a284659352932143a962a842843263403240321021949132329021606310609296429042) = box26365_14_gram184_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0x52a35293532121303210a29752a3a2935293a953a321532121402130a386a186a165a284659352932143a962a842843263403240321021949132329021606310609296429042 box26365_14_gram184_run0_eq (box26365_14_gram184_run32_eq)

def box26365_14_gram184 : Tree 12 := .close 35 0x52a35293532121303210a29752a3a2935293a953a321532121402130a386a186a165a284659352932143a962a842843263403240321021949132329021606310609296429042
private theorem box26365_14_gram184_checked : box26365_14_gram184.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram182_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram184_run (by decide +kernel)

def box26365_14_gram182 : Tree 12 := .split 0 0x0 2 9 (-96485009565134) box26365_14_gram183 box26365_14_gram184
private theorem box26365_14_gram182_checked : box26365_14_gram182.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram181_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram182_run box26365_14_gram182_left_eq box26365_14_gram182_right_eq box26365_14_gram183_checked box26365_14_gram184_checked

private def box26365_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram181_right.bind (run row26365Orientation.signs 8 0x80424280824084308420804384628042))).map Grid.toRows)
private def box26365_14_gram185_run0 : Option (Grid 12) := box26365_14_gram185_run0Rows.map Grid.ofRows
private theorem box26365_14_gram185_run0_eq : (box26365_14_gram181_right.bind (run row26365Orientation.signs 8 0x80424280824084308420804384628042)) = box26365_14_gram185_run0 := by decide +kernel

private theorem box26365_14_gram185_run : box26365_14_gram181_right.bind (run row26365Orientation.signs 8 0x80424280824084308420804384628042) = box26365_14_gram185_run0 :=
  box26365_14_gram185_run0_eq

def box26365_14_gram185 : Tree 12 := .close 8 0x80424280824084308420804384628042
private theorem box26365_14_gram185_checked : box26365_14_gram185.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram181_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram185_run (by decide +kernel)

def box26365_14_gram181 : Tree 12 := .split 0 0x0 2 4 (-69680062917691) box26365_14_gram182 box26365_14_gram185
private theorem box26365_14_gram181_checked : box26365_14_gram181.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram180_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram181_run box26365_14_gram181_left_eq box26365_14_gram181_right_eq box26365_14_gram182_checked box26365_14_gram185_checked

private def box26365_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram180_right.bind (run row26365Orientation.signs 19 0x2194913242312130219432404210213032403210219491322130321021949132213032909062))).map Grid.toRows)
private def box26365_14_gram186_run0 : Option (Grid 12) := box26365_14_gram186_run0Rows.map Grid.ofRows
private theorem box26365_14_gram186_run0_eq : (box26365_14_gram180_right.bind (run row26365Orientation.signs 19 0x2194913242312130219432404210213032403210219491322130321021949132213032909062)) = box26365_14_gram186_run0 := by decide +kernel

private theorem box26365_14_gram186_run : box26365_14_gram180_right.bind (run row26365Orientation.signs 19 0x2194913242312130219432404210213032403210219491322130321021949132213032909062) = box26365_14_gram186_run0 :=
  box26365_14_gram186_run0_eq

private def box26365_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram186_run0 0 0 2 4 (-72381872864674) false).map Grid.toRows)
private def box26365_14_gram186_left : Option (Grid 12) := box26365_14_gram186_leftRows.map Grid.ofRows
private theorem box26365_14_gram186_left_eq : splitChild? row26365Orientation.signs box26365_14_gram186_run0 0 0 2 4 (-72381872864674) false = box26365_14_gram186_left := by decide +kernel

private def box26365_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram186_run0 0 0 2 4 (-72381872864674) true).map Grid.toRows)
private def box26365_14_gram186_right : Option (Grid 12) := box26365_14_gram186_rightRows.map Grid.ofRows
private theorem box26365_14_gram186_right_eq : splitChild? row26365Orientation.signs box26365_14_gram186_run0 0 0 2 4 (-72381872864674) true = box26365_14_gram186_right := by decide +kernel

private def box26365_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram186_left.bind (run row26365Orientation.signs 32 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9a386a186a165a9538143a76265a1a951a251a3218460634021402130a386a186a165529365438143214380437692639260928462a84296429042843263403240))).map Grid.toRows)
private def box26365_14_gram187_run0 : Option (Grid 12) := box26365_14_gram187_run0Rows.map Grid.ofRows
private theorem box26365_14_gram187_run0_eq : (box26365_14_gram186_left.bind (run row26365Orientation.signs 32 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9a386a186a165a9538143a76265a1a951a251a3218460634021402130a386a186a165529365438143214380437692639260928462a84296429042843263403240)) = box26365_14_gram187_run0 := by decide +kernel

private def box26365_14_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram187_run0.bind (run row26365Orientation.signs 32 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9))).map Grid.toRows)
private def box26365_14_gram187_run32 : Option (Grid 12) := box26365_14_gram187_run32Rows.map Grid.ofRows
private theorem box26365_14_gram187_run32_eq : (box26365_14_gram187_run0.bind (run row26365Orientation.signs 32 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9)) = box26365_14_gram187_run32 := by decide +kernel

private def box26365_14_gram187_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram187_run32.bind (run row26365Orientation.signs 2 0x53a25392))).map Grid.toRows)
private def box26365_14_gram187_run64 : Option (Grid 12) := box26365_14_gram187_run64Rows.map Grid.ofRows
private theorem box26365_14_gram187_run64_eq : (box26365_14_gram187_run32.bind (run row26365Orientation.signs 2 0x53a25392)) = box26365_14_gram187_run64 := by decide +kernel

private theorem box26365_14_gram187_run : box26365_14_gram186_left.bind (run row26365Orientation.signs 66 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9a386a186a165a9538143a76265a1a951a251a3218460634021402130a386a186a165529365438143214380437692639260928462a84296429042843263403240) = box26365_14_gram187_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9a386a186a165a9538143a76265a1a951a251a3218460634021402130a386a186a165529365438143214380437692639260928462a84296429042843263403240 box26365_14_gram187_run0_eq (run_from_eq row26365Orientation.signs 32 2 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9 box26365_14_gram187_run32_eq (box26365_14_gram187_run64_eq))

def box26365_14_gram187 : Tree 12 := .close 66 0x53a2539252a1a2715271a2519341213071203210a386a18691a571a5a19575a35293a753814361437392a972a76263427532843291327032a2514231a3212130321073a9a386a186a165a9538143a76265a1a951a251a3218460634021402130a386a186a165529365438143214380437692639260928462a84296429042843263403240
private theorem box26365_14_gram187_checked : box26365_14_gram187.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram186_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram187_run (by decide +kernel)

private def box26365_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram186_right.bind (run row26365Orientation.signs 3 0x402121404210))).map Grid.toRows)
private def box26365_14_gram188_run0 : Option (Grid 12) := box26365_14_gram188_run0Rows.map Grid.ofRows
private theorem box26365_14_gram188_run0_eq : (box26365_14_gram186_right.bind (run row26365Orientation.signs 3 0x402121404210)) = box26365_14_gram188_run0 := by decide +kernel

private theorem box26365_14_gram188_run : box26365_14_gram186_right.bind (run row26365Orientation.signs 3 0x402121404210) = box26365_14_gram188_run0 :=
  box26365_14_gram188_run0_eq

def box26365_14_gram188 : Tree 12 := .close 3 0x402121404210
private theorem box26365_14_gram188_checked : box26365_14_gram188.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram186_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram188_run (by decide +kernel)

def box26365_14_gram186 : Tree 12 := .split 19 0x2194913242312130219432404210213032403210219491322130321021949132213032909062 2 4 (-72381872864674) box26365_14_gram187 box26365_14_gram188
private theorem box26365_14_gram186_checked : box26365_14_gram186.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram180_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram186_run box26365_14_gram186_left_eq box26365_14_gram186_right_eq box26365_14_gram187_checked box26365_14_gram188_checked

def box26365_14_gram180 : Tree 12 := .split 0 0x0 2 9 (-73916127129659) box26365_14_gram181 box26365_14_gram186
private theorem box26365_14_gram180_checked : box26365_14_gram180.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram166_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram180_run box26365_14_gram180_left_eq box26365_14_gram180_right_eq box26365_14_gram181_checked box26365_14_gram186_checked

def box26365_14_gram166 : Tree 12 := .split 0 0x0 2 4 (-106642607004708) box26365_14_gram167 box26365_14_gram180
theorem box26365_14_gram166_checked : box26365_14_gram166.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram166_run box26365_14_gram166_left_eq box26365_14_gram166_right_eq box26365_14_gram167_checked box26365_14_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
