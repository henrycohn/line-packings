module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05.Bounds

/-! # Gram checks for row 23860 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram0_left.bind (run row23860Orientation.signs 30 0x738575327385753273857532738575327385753250212130321073852153213032102153753221303210738521537532213032107385215321303210))).map Grid.toRows)
private def box23860_5_gram1_run0 : Option (Grid 12) := box23860_5_gram1_run0Rows.map Grid.ofRows
private theorem box23860_5_gram1_run0_eq : (box23860_5_gram0_left.bind (run row23860Orientation.signs 30 0x738575327385753273857532738575327385753250212130321073852153213032102153753221303210738521537532213032107385215321303210)) = box23860_5_gram1_run0 := by decide +kernel

private theorem box23860_5_gram1_run : box23860_5_gram0_left.bind (run row23860Orientation.signs 30 0x738575327385753273857532738575327385753250212130321073852153213032102153753221303210738521537532213032107385215321303210) = box23860_5_gram1_run0 :=
  box23860_5_gram1_run0_eq

private def box23860_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram1_run0 0 0 1 11 (63442039038289) false).map Grid.toRows)
private def box23860_5_gram1_left : Option (Grid 12) := box23860_5_gram1_leftRows.map Grid.ofRows
private theorem box23860_5_gram1_left_eq : splitChild? row23860Orientation.signs box23860_5_gram1_run0 0 0 1 11 (63442039038289) false = box23860_5_gram1_left := by decide +kernel

private def box23860_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram1_run0 0 0 1 11 (63442039038289) true).map Grid.toRows)
private def box23860_5_gram1_right : Option (Grid 12) := box23860_5_gram1_rightRows.map Grid.ofRows
private theorem box23860_5_gram1_right_eq : splitChild? row23860Orientation.signs box23860_5_gram1_run0 0 0 1 11 (63442039038289) true = box23860_5_gram1_right := by decide +kernel

private def box23860_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram1_left.bind (run row23860Orientation.signs 32 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b15461934253215391436342405143215021324021304253215354b140514321502132402130b1544253215354b140514321502132402130b154425354b143213240b154425354b1432142b561b4b15454b1b251))).map Grid.toRows)
private def box23860_5_gram2_run0 : Option (Grid 12) := box23860_5_gram2_run0Rows.map Grid.ofRows
private theorem box23860_5_gram2_run0_eq : (box23860_5_gram1_left.bind (run row23860Orientation.signs 32 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b15461934253215391436342405143215021324021304253215354b140514321502132402130b1544253215354b140514321502132402130b154425354b143213240b154425354b1432142b561b4b15454b1b251)) = box23860_5_gram2_run0 := by decide +kernel

private def box23860_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram2_run0.bind (run row23860Orientation.signs 32 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b154619342532153914363424051432150213240))).map Grid.toRows)
private def box23860_5_gram2_run32 : Option (Grid 12) := box23860_5_gram2_run32Rows.map Grid.ofRows
private theorem box23860_5_gram2_run32_eq : (box23860_5_gram2_run0.bind (run row23860Orientation.signs 32 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b154619342532153914363424051432150213240)) = box23860_5_gram2_run32 := by decide +kernel

private def box23860_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram2_run32.bind (run row23860Orientation.signs 32 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b960))).map Grid.toRows)
private def box23860_5_gram2_run64 : Option (Grid 12) := box23860_5_gram2_run64Rows.map Grid.ofRows
private theorem box23860_5_gram2_run64_eq : (box23860_5_gram2_run32.bind (run row23860Orientation.signs 32 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b960)) = box23860_5_gram2_run64 := by decide +kernel

private def box23860_5_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram2_run64.bind (run row23860Orientation.signs 19 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a7809697857385))).map Grid.toRows)
private def box23860_5_gram2_run96 : Option (Grid 12) := box23860_5_gram2_run96Rows.map Grid.ofRows
private theorem box23860_5_gram2_run96_eq : (box23860_5_gram2_run64.bind (run row23860Orientation.signs 19 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a7809697857385)) = box23860_5_gram2_run96 := by decide +kernel

private theorem box23860_5_gram2_run : box23860_5_gram1_left.bind (run row23860Orientation.signs 115 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b15461934253215391436342405143215021324021304253215354b140514321502132402130b1544253215354b140514321502132402130b154425354b143213240b154425354b1432142b561b4b15454b1b251) = box23860_5_gram2_run96 :=
  run_from_eq row23860Orientation.signs 32 83 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b15461934253215391436342405143215021324021304253215354b140514321502132402130b1544253215354b140514321502132402130b154425354b143213240b154425354b1432142b561b4b15454b1b251 box23860_5_gram2_run0_eq (run_from_eq row23860Orientation.signs 32 51 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b154619342532153914363424051432150213240 box23860_5_gram2_run32_eq (run_from_eq row23860Orientation.signs 32 19 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b960 box23860_5_gram2_run64_eq (box23860_5_gram2_run96_eq)))

def box23860_5_gram2 : Tree 12 := .close 115 0x74a994a7978597a47532743298b195814321b9609460213074a991b8b09894a780969785738597a460427532743298b1b981958143218690b9609460324091b894a7738597a49863975342539543634260427532743286b19581b0514051432150218690b96094603240213080967385b15461939863425321539143634260429532753286b154b1b0519231432132402130b15461934253215391436342405143215021324021304253215354b140514321502132402130b1544253215354b140514321502132402130b154425354b143213240b154425354b1432142b561b4b15454b1b251
private theorem box23860_5_gram2_checked : box23860_5_gram2.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram2_run (by decide +kernel)

private def box23860_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_5_gram3_run0 : Option (Grid 12) := box23860_5_gram3_run0Rows.map Grid.ofRows
private theorem box23860_5_gram3_run0_eq : (box23860_5_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_5_gram3_run0 := by decide +kernel

private theorem box23860_5_gram3_run : box23860_5_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_5_gram3_run0 :=
  box23860_5_gram3_run0_eq

private def box23860_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram3_run0 0 0 0 5 (163571857994420) false).map Grid.toRows)
private def box23860_5_gram3_left : Option (Grid 12) := box23860_5_gram3_leftRows.map Grid.ofRows
private theorem box23860_5_gram3_left_eq : splitChild? row23860Orientation.signs box23860_5_gram3_run0 0 0 0 5 (163571857994420) false = box23860_5_gram3_left := by decide +kernel

private def box23860_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram3_run0 0 0 0 5 (163571857994420) true).map Grid.toRows)
private def box23860_5_gram3_right : Option (Grid 12) := box23860_5_gram3_rightRows.map Grid.ofRows
private theorem box23860_5_gram3_right_eq : splitChild? row23860Orientation.signs box23860_5_gram3_run0 0 0 0 5 (163571857994420) true = box23860_5_gram3_right := by decide +kernel

private def box23860_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram3_left.bind (run row23860Orientation.signs 32 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a9738597a49753956260529532753274324251405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310))).map Grid.toRows)
private def box23860_5_gram4_run0 : Option (Grid 12) := box23860_5_gram4_run0Rows.map Grid.ofRows
private theorem box23860_5_gram4_run0_eq : (box23860_5_gram3_left.bind (run row23860Orientation.signs 32 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a9738597a49753956260529532753274324251405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310)) = box23860_5_gram4_run0 := by decide +kernel

private def box23860_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram4_run0.bind (run row23860Orientation.signs 22 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a97385))).map Grid.toRows)
private def box23860_5_gram4_run32 : Option (Grid 12) := box23860_5_gram4_run32Rows.map Grid.ofRows
private theorem box23860_5_gram4_run32_eq : (box23860_5_gram4_run0.bind (run row23860Orientation.signs 22 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a97385)) = box23860_5_gram4_run32 := by decide +kernel

private theorem box23860_5_gram4_run : box23860_5_gram3_left.bind (run row23860Orientation.signs 54 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a9738597a49753956260529532753274324251405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310) = box23860_5_gram4_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a9738597a49753956260529532753274324251405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310 box23860_5_gram4_run0_eq (box23860_5_gram4_run32_eq)

def box23860_5_gram4 : Tree 12 := .close 54 0x94a797a497539532753274329231432195609460926042609160215065406140213053104210321074a9738597a49753956260529532753274324251405192314321502164b094609260426091602150614021305310321061b5738560527532b05140515021215065405310
private theorem box23860_5_gram4_checked : box23860_5_gram4.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram4_run (by decide +kernel)

private def box23860_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram3_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_5_gram5_run0 : Option (Grid 12) := box23860_5_gram5_run0Rows.map Grid.ofRows
private theorem box23860_5_gram5_run0_eq : (box23860_5_gram3_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_5_gram5_run0 := by decide +kernel

private theorem box23860_5_gram5_run : box23860_5_gram3_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_5_gram5_run0 :=
  box23860_5_gram5_run0_eq

private def box23860_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram5_run0 0 0 1 11 (87017731008459) false).map Grid.toRows)
private def box23860_5_gram5_left : Option (Grid 12) := box23860_5_gram5_leftRows.map Grid.ofRows
private theorem box23860_5_gram5_left_eq : splitChild? row23860Orientation.signs box23860_5_gram5_run0 0 0 1 11 (87017731008459) false = box23860_5_gram5_left := by decide +kernel

private def box23860_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram5_run0 0 0 1 11 (87017731008459) true).map Grid.toRows)
private def box23860_5_gram5_right : Option (Grid 12) := box23860_5_gram5_rightRows.map Grid.ofRows
private theorem box23860_5_gram5_right_eq : splitChild? row23860Orientation.signs box23860_5_gram5_run0 0 0 1 11 (87017731008459) true = box23860_5_gram5_right := by decide +kernel

private def box23860_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram5_left.bind (run row23860Orientation.signs 5 0x4321b310425354b1b051))).map Grid.toRows)
private def box23860_5_gram6_run0 : Option (Grid 12) := box23860_5_gram6_run0Rows.map Grid.ofRows
private theorem box23860_5_gram6_run0_eq : (box23860_5_gram5_left.bind (run row23860Orientation.signs 5 0x4321b310425354b1b051)) = box23860_5_gram6_run0 := by decide +kernel

private theorem box23860_5_gram6_run : box23860_5_gram5_left.bind (run row23860Orientation.signs 5 0x4321b310425354b1b051) = box23860_5_gram6_run0 :=
  box23860_5_gram6_run0_eq

private def box23860_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram6_run0 0 0 0 5 (184234024426866) false).map Grid.toRows)
private def box23860_5_gram6_left : Option (Grid 12) := box23860_5_gram6_leftRows.map Grid.ofRows
private theorem box23860_5_gram6_left_eq : splitChild? row23860Orientation.signs box23860_5_gram6_run0 0 0 0 5 (184234024426866) false = box23860_5_gram6_left := by decide +kernel

private def box23860_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram6_run0 0 0 0 5 (184234024426866) true).map Grid.toRows)
private def box23860_5_gram6_right : Option (Grid 12) := box23860_5_gram6_rightRows.map Grid.ofRows
private theorem box23860_5_gram6_right_eq : splitChild? row23860Orientation.signs box23860_5_gram6_run0 0 0 0 5 (184234024426866) true = box23860_5_gram6_right := by decide +kernel

private def box23860_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram6_left.bind (run row23860Orientation.signs 32 0x94602130321073852153605275326540213032107385215360527532654021303210738560527532654021303210738521537532321073854051215095305310))).map Grid.toRows)
private def box23860_5_gram7_run0 : Option (Grid 12) := box23860_5_gram7_run0Rows.map Grid.ofRows
private theorem box23860_5_gram7_run0_eq : (box23860_5_gram6_left.bind (run row23860Orientation.signs 32 0x94602130321073852153605275326540213032107385215360527532654021303210738560527532654021303210738521537532321073854051215095305310)) = box23860_5_gram7_run0 := by decide +kernel

private theorem box23860_5_gram7_run : box23860_5_gram6_left.bind (run row23860Orientation.signs 32 0x94602130321073852153605275326540213032107385215360527532654021303210738560527532654021303210738521537532321073854051215095305310) = box23860_5_gram7_run0 :=
  box23860_5_gram7_run0_eq

private def box23860_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram7_run0 0 0 1 11 (75229885023374) false).map Grid.toRows)
private def box23860_5_gram7_left : Option (Grid 12) := box23860_5_gram7_leftRows.map Grid.ofRows
private theorem box23860_5_gram7_left_eq : splitChild? row23860Orientation.signs box23860_5_gram7_run0 0 0 1 11 (75229885023374) false = box23860_5_gram7_left := by decide +kernel

private def box23860_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram7_run0 0 0 1 11 (75229885023374) true).map Grid.toRows)
private def box23860_5_gram7_right : Option (Grid 12) := box23860_5_gram7_rightRows.map Grid.ofRows
private theorem box23860_5_gram7_right_eq : splitChild? row23860Orientation.signs box23860_5_gram7_run0 0 0 1 11 (75229885023374) true = box23860_5_gram7_right := by decide +kernel

private def box23860_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram7_left.bind (run row23860Orientation.signs 30 0x74a994a797a4975395437532743294603240431074a994a7738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210))).map Grid.toRows)
private def box23860_5_gram8_run0 : Option (Grid 12) := box23860_5_gram8_run0Rows.map Grid.ofRows
private theorem box23860_5_gram8_run0_eq : (box23860_5_gram7_left.bind (run row23860Orientation.signs 30 0x74a994a797a4975395437532743294603240431074a994a7738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210)) = box23860_5_gram8_run0 := by decide +kernel

private theorem box23860_5_gram8_run : box23860_5_gram7_left.bind (run row23860Orientation.signs 30 0x74a994a797a4975395437532743294603240431074a994a7738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210) = box23860_5_gram8_run0 :=
  box23860_5_gram8_run0_eq

def box23860_5_gram8 : Tree 12 := .close 30 0x74a994a797a4975395437532743294603240431074a994a7738597a49753745342536052753243514051954191b0b96065407385753254b1b0513210
private theorem box23860_5_gram8_checked : box23860_5_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram8_run (by decide +kernel)

private def box23860_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram7_right.bind (run row23860Orientation.signs 29 0x94a797a497539460954074a994a795b6738597a497537453753264b0b96094603240431095b6738542536052753243514051b960654054b1b051))).map Grid.toRows)
private def box23860_5_gram9_run0 : Option (Grid 12) := box23860_5_gram9_run0Rows.map Grid.ofRows
private theorem box23860_5_gram9_run0_eq : (box23860_5_gram7_right.bind (run row23860Orientation.signs 29 0x94a797a497539460954074a994a795b6738597a497537453753264b0b96094603240431095b6738542536052753243514051b960654054b1b051)) = box23860_5_gram9_run0 := by decide +kernel

private theorem box23860_5_gram9_run : box23860_5_gram7_right.bind (run row23860Orientation.signs 29 0x94a797a497539460954074a994a795b6738597a497537453753264b0b96094603240431095b6738542536052753243514051b960654054b1b051) = box23860_5_gram9_run0 :=
  box23860_5_gram9_run0_eq

def box23860_5_gram9 : Tree 12 := .close 29 0x94a797a497539460954074a994a795b6738597a497537453753264b0b96094603240431095b6738542536052753243514051b960654054b1b051
private theorem box23860_5_gram9_checked : box23860_5_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram9_run (by decide +kernel)

def box23860_5_gram7 : Tree 12 := .split 32 0x94602130321073852153605275326540213032107385215360527532654021303210738560527532654021303210738521537532321073854051215095305310 1 11 (75229885023374) box23860_5_gram8 box23860_5_gram9
private theorem box23860_5_gram7_checked : box23860_5_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_5_gram7_run box23860_5_gram7_left_eq box23860_5_gram7_right_eq box23860_5_gram8_checked box23860_5_gram9_checked

private def box23860_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram6_right.bind (run row23860Orientation.signs 18 0x738575327385753232107385215375323210738521537532321043514051215095305310))).map Grid.toRows)
private def box23860_5_gram10_run0 : Option (Grid 12) := box23860_5_gram10_run0Rows.map Grid.ofRows
private theorem box23860_5_gram10_run0_eq : (box23860_5_gram6_right.bind (run row23860Orientation.signs 18 0x738575327385753232107385215375323210738521537532321043514051215095305310)) = box23860_5_gram10_run0 := by decide +kernel

private theorem box23860_5_gram10_run : box23860_5_gram6_right.bind (run row23860Orientation.signs 18 0x738575327385753232107385215375323210738521537532321043514051215095305310) = box23860_5_gram10_run0 :=
  box23860_5_gram10_run0_eq

private def box23860_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram10_run0 0 0 1 11 (75229885023374) false).map Grid.toRows)
private def box23860_5_gram10_left : Option (Grid 12) := box23860_5_gram10_leftRows.map Grid.ofRows
private theorem box23860_5_gram10_left_eq : splitChild? row23860Orientation.signs box23860_5_gram10_run0 0 0 1 11 (75229885023374) false = box23860_5_gram10_left := by decide +kernel

private def box23860_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram10_run0 0 0 1 11 (75229885023374) true).map Grid.toRows)
private def box23860_5_gram10_right : Option (Grid 12) := box23860_5_gram10_rightRows.map Grid.ofRows
private theorem box23860_5_gram10_right_eq : splitChild? row23860Orientation.signs box23860_5_gram10_run0 0 0 1 11 (75229885023374) true = box23860_5_gram10_right := by decide +kernel

private def box23860_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram10_left.bind (run row23860Orientation.signs 32 0x4397739597a47532743274a994a79785738597a442537532743298b1324074a994a7738597a498b39753425395437532743243514051953194b091b0b9603240425354b1b351b051))).map Grid.toRows)
private def box23860_5_gram11_run0 : Option (Grid 12) := box23860_5_gram11_run0Rows.map Grid.ofRows
private theorem box23860_5_gram11_run0_eq : (box23860_5_gram10_left.bind (run row23860Orientation.signs 32 0x4397739597a47532743274a994a79785738597a442537532743298b1324074a994a7738597a498b39753425395437532743243514051953194b091b0b9603240425354b1b351b051)) = box23860_5_gram11_run0 := by decide +kernel

private def box23860_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram11_run0.bind (run row23860Orientation.signs 4 0x4397739597a47532))).map Grid.toRows)
private def box23860_5_gram11_run32 : Option (Grid 12) := box23860_5_gram11_run32Rows.map Grid.ofRows
private theorem box23860_5_gram11_run32_eq : (box23860_5_gram11_run0.bind (run row23860Orientation.signs 4 0x4397739597a47532)) = box23860_5_gram11_run32 := by decide +kernel

private theorem box23860_5_gram11_run : box23860_5_gram10_left.bind (run row23860Orientation.signs 36 0x4397739597a47532743274a994a79785738597a442537532743298b1324074a994a7738597a498b39753425395437532743243514051953194b091b0b9603240425354b1b351b051) = box23860_5_gram11_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x4397739597a47532743274a994a79785738597a442537532743298b1324074a994a7738597a498b39753425395437532743243514051953194b091b0b9603240425354b1b351b051 box23860_5_gram11_run0_eq (box23860_5_gram11_run32_eq)

def box23860_5_gram11 : Tree 12 := .close 36 0x4397739597a47532743274a994a79785738597a442537532743298b1324074a994a7738597a498b39753425395437532743243514051953194b091b0b9603240425354b1b351b051
private theorem box23860_5_gram11_checked : box23860_5_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram11_run (by decide +kernel)

private def box23860_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram10_right.bind (run row23860Orientation.signs 32 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240843074a994a7738580b497a497534253753274323240738542537532954194b0324073854253753243514051953191b0b960324073854253753284b154b1b051))).map Grid.toRows)
private def box23860_5_gram12_run0 : Option (Grid 12) := box23860_5_gram12_run0Rows.map Grid.ofRows
private theorem box23860_5_gram12_run0_eq : (box23860_5_gram10_right.bind (run row23860Orientation.signs 32 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240843074a994a7738580b497a497534253753274323240738542537532954194b0324073854253753243514051953191b0b960324073854253753284b154b1b051)) = box23860_5_gram12_run0 := by decide +kernel

private def box23860_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram12_run0.bind (run row23860Orientation.signs 32 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240))).map Grid.toRows)
private def box23860_5_gram12_run32 : Option (Grid 12) := box23860_5_gram12_run32Rows.map Grid.ofRows
private theorem box23860_5_gram12_run32_eq : (box23860_5_gram12_run0.bind (run row23860Orientation.signs 32 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240)) = box23860_5_gram12_run32 := by decide +kernel

private def box23860_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram12_run32.bind (run row23860Orientation.signs 7 0x9173714343727342743271323240))).map Grid.toRows)
private def box23860_5_gram12_run64 : Option (Grid 12) := box23860_5_gram12_run64Rows.map Grid.ofRows
private theorem box23860_5_gram12_run64_eq : (box23860_5_gram12_run32.bind (run row23860Orientation.signs 7 0x9173714343727342743271323240)) = box23860_5_gram12_run64 := by decide +kernel

private theorem box23860_5_gram12_run : box23860_5_gram10_right.bind (run row23860Orientation.signs 71 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240843074a994a7738580b497a497534253753274323240738542537532954194b0324073854253753243514051953191b0b960324073854253753284b154b1b051) = box23860_5_gram12_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240843074a994a7738580b497a497534253753274323240738542537532954194b0324073854253753243514051953191b0b960324073854253753284b154b1b051 box23860_5_gram12_run0_eq (run_from_eq row23860Orientation.signs 32 7 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240 box23860_5_gram12_run32_eq (box23860_5_gram12_run64_eq))

def box23860_5_gram12 : Tree 12 := .close 71 0x917371434372734274327132324074a994a7738571b497a4b78442739753734275327432843074a994a7b795738580b497a4975375327432843074a994a7738580b497a497534253753274323240843074a994a7738580b497a497534253753274323240738542537532954194b0324073854253753243514051953191b0b960324073854253753284b154b1b051
private theorem box23860_5_gram12_checked : box23860_5_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram12_run (by decide +kernel)

def box23860_5_gram10 : Tree 12 := .split 18 0x738575327385753232107385215375323210738521537532321043514051215095305310 1 11 (75229885023374) box23860_5_gram11 box23860_5_gram12
private theorem box23860_5_gram10_checked : box23860_5_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram10_run box23860_5_gram10_left_eq box23860_5_gram10_right_eq box23860_5_gram11_checked box23860_5_gram12_checked

def box23860_5_gram6 : Tree 12 := .split 5 0x4321b310425354b1b051 0 5 (184234024426866) box23860_5_gram7 box23860_5_gram10
private theorem box23860_5_gram6_checked : box23860_5_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_5_gram6_run box23860_5_gram6_left_eq box23860_5_gram6_right_eq box23860_5_gram7_checked box23860_5_gram10_checked

private def box23860_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram5_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_5_gram13_run0 : Option (Grid 12) := box23860_5_gram13_run0Rows.map Grid.ofRows
private theorem box23860_5_gram13_run0_eq : (box23860_5_gram5_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_5_gram13_run0 := by decide +kernel

private theorem box23860_5_gram13_run : box23860_5_gram5_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_5_gram13_run0 :=
  box23860_5_gram13_run0_eq

private def box23860_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram13_run0 0 0 0 5 (184234024426866) false).map Grid.toRows)
private def box23860_5_gram13_left : Option (Grid 12) := box23860_5_gram13_leftRows.map Grid.ofRows
private theorem box23860_5_gram13_left_eq : splitChild? row23860Orientation.signs box23860_5_gram13_run0 0 0 0 5 (184234024426866) false = box23860_5_gram13_left := by decide +kernel

private def box23860_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram13_run0 0 0 0 5 (184234024426866) true).map Grid.toRows)
private def box23860_5_gram13_right : Option (Grid 12) := box23860_5_gram13_rightRows.map Grid.ofRows
private theorem box23860_5_gram13_right_eq : splitChild? row23860Orientation.signs box23860_5_gram13_run0 0 0 0 5 (184234024426866) true = box23860_5_gram13_right := by decide +kernel

private def box23860_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram13_left.bind (run row23860Orientation.signs 32 0x73857532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532946091602130321073852153753264b061b04310321061b573852153605275324351b0514051654095305310))).map Grid.toRows)
private def box23860_5_gram14_run0 : Option (Grid 12) := box23860_5_gram14_run0Rows.map Grid.ofRows
private theorem box23860_5_gram14_run0_eq : (box23860_5_gram13_left.bind (run row23860Orientation.signs 32 0x73857532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532946091602130321073852153753264b061b04310321061b573852153605275324351b0514051654095305310)) = box23860_5_gram14_run0 := by decide +kernel

private def box23860_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram14_run0.bind (run row23860Orientation.signs 22 0x7385753221303210738521537532213032107385215375322130321073852153753221303210738521537532))).map Grid.toRows)
private def box23860_5_gram14_run32 : Option (Grid 12) := box23860_5_gram14_run32Rows.map Grid.ofRows
private theorem box23860_5_gram14_run32_eq : (box23860_5_gram14_run0.bind (run row23860Orientation.signs 22 0x7385753221303210738521537532213032107385215375322130321073852153753221303210738521537532)) = box23860_5_gram14_run32 := by decide +kernel

private theorem box23860_5_gram14_run : box23860_5_gram13_left.bind (run row23860Orientation.signs 54 0x73857532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532946091602130321073852153753264b061b04310321061b573852153605275324351b0514051654095305310) = box23860_5_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x73857532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532946091602130321073852153753264b061b04310321061b573852153605275324351b0514051654095305310 box23860_5_gram14_run0_eq (box23860_5_gram14_run32_eq)

private def box23860_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram14_run32 0 0 1 11 (98805576993544) false).map Grid.toRows)
private def box23860_5_gram14_left : Option (Grid 12) := box23860_5_gram14_leftRows.map Grid.ofRows
private theorem box23860_5_gram14_left_eq : splitChild? row23860Orientation.signs box23860_5_gram14_run32 0 0 1 11 (98805576993544) false = box23860_5_gram14_left := by decide +kernel

private def box23860_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram14_run32 0 0 1 11 (98805576993544) true).map Grid.toRows)
private def box23860_5_gram14_right : Option (Grid 12) := box23860_5_gram14_rightRows.map Grid.ofRows
private theorem box23860_5_gram14_right_eq : splitChild? row23860Orientation.signs box23860_5_gram14_run32 0 0 1 11 (98805576993544) true = box23860_5_gram14_right := by decide +kernel

private def box23860_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram14_left.bind (run row23860Orientation.signs 22 0x74a994a797a497539540742074a994a795b697a49753745342537053703243514051b960956254b1b0519231))).map Grid.toRows)
private def box23860_5_gram15_run0 : Option (Grid 12) := box23860_5_gram15_run0Rows.map Grid.ofRows
private theorem box23860_5_gram15_run0_eq : (box23860_5_gram14_left.bind (run row23860Orientation.signs 22 0x74a994a797a497539540742074a994a795b697a49753745342537053703243514051b960956254b1b0519231)) = box23860_5_gram15_run0 := by decide +kernel

private theorem box23860_5_gram15_run : box23860_5_gram14_left.bind (run row23860Orientation.signs 22 0x74a994a797a497539540742074a994a795b697a49753745342537053703243514051b960956254b1b0519231) = box23860_5_gram15_run0 :=
  box23860_5_gram15_run0_eq

def box23860_5_gram15 : Tree 12 := .close 22 0x74a994a797a497539540742074a994a795b697a49753745342537053703243514051b960956254b1b0519231
private theorem box23860_5_gram15_checked : box23860_5_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram15_run (by decide +kernel)

private def box23860_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram14_right.bind (run row23860Orientation.signs 32 0x2054547342734253754343727342426074a994a797a4975374534253605243514051954194b064b0b96091609540654074a994a761b5738597a4975374539562753254b1b051923161b021303210))).map Grid.toRows)
private def box23860_5_gram16_run0 : Option (Grid 12) := box23860_5_gram16_run0Rows.map Grid.ofRows
private theorem box23860_5_gram16_run0_eq : (box23860_5_gram14_right.bind (run row23860Orientation.signs 32 0x2054547342734253754343727342426074a994a797a4975374534253605243514051954194b064b0b96091609540654074a994a761b5738597a4975374539562753254b1b051923161b021303210)) = box23860_5_gram16_run0 := by decide +kernel

private def box23860_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram16_run0.bind (run row23860Orientation.signs 7 0x2054547342734253754343727342))).map Grid.toRows)
private def box23860_5_gram16_run32 : Option (Grid 12) := box23860_5_gram16_run32Rows.map Grid.ofRows
private theorem box23860_5_gram16_run32_eq : (box23860_5_gram16_run0.bind (run row23860Orientation.signs 7 0x2054547342734253754343727342)) = box23860_5_gram16_run32 := by decide +kernel

private theorem box23860_5_gram16_run : box23860_5_gram14_right.bind (run row23860Orientation.signs 39 0x2054547342734253754343727342426074a994a797a4975374534253605243514051954194b064b0b96091609540654074a994a761b5738597a4975374539562753254b1b051923161b021303210) = box23860_5_gram16_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x2054547342734253754343727342426074a994a797a4975374534253605243514051954194b064b0b96091609540654074a994a761b5738597a4975374539562753254b1b051923161b021303210 box23860_5_gram16_run0_eq (box23860_5_gram16_run32_eq)

def box23860_5_gram16 : Tree 12 := .close 39 0x2054547342734253754343727342426074a994a797a4975374534253605243514051954194b064b0b96091609540654074a994a761b5738597a4975374539562753254b1b051923161b021303210
private theorem box23860_5_gram16_checked : box23860_5_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram16_run (by decide +kernel)

def box23860_5_gram14 : Tree 12 := .split 54 0x73857532213032107385215375322130321073852153753221303210738521537532213032107385215375322130321073852153753221303210738521537532946091602130321073852153753264b061b04310321061b573852153605275324351b0514051654095305310 1 11 (98805576993544) box23860_5_gram15 box23860_5_gram16
private theorem box23860_5_gram14_checked : box23860_5_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box23860_5_gram14_run box23860_5_gram14_left_eq box23860_5_gram14_right_eq box23860_5_gram15_checked box23860_5_gram16_checked

private def box23860_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram13_right.bind (run row23860Orientation.signs 11 0x73857532321073852153753232102153215095305310))).map Grid.toRows)
private def box23860_5_gram17_run0 : Option (Grid 12) := box23860_5_gram17_run0Rows.map Grid.ofRows
private theorem box23860_5_gram17_run0_eq : (box23860_5_gram13_right.bind (run row23860Orientation.signs 11 0x73857532321073852153753232102153215095305310)) = box23860_5_gram17_run0 := by decide +kernel

private theorem box23860_5_gram17_run : box23860_5_gram13_right.bind (run row23860Orientation.signs 11 0x73857532321073852153753232102153215095305310) = box23860_5_gram17_run0 :=
  box23860_5_gram17_run0_eq

private def box23860_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram17_run0 0 0 1 11 (98805576993544) false).map Grid.toRows)
private def box23860_5_gram17_left : Option (Grid 12) := box23860_5_gram17_leftRows.map Grid.ofRows
private theorem box23860_5_gram17_left_eq : splitChild? row23860Orientation.signs box23860_5_gram17_run0 0 0 1 11 (98805576993544) false = box23860_5_gram17_left := by decide +kernel

private def box23860_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram17_run0 0 0 1 11 (98805576993544) true).map Grid.toRows)
private def box23860_5_gram17_right : Option (Grid 12) := box23860_5_gram17_rightRows.map Grid.ofRows
private theorem box23860_5_gram17_right_eq : splitChild? row23860Orientation.signs box23860_5_gram17_run0 0 0 1 11 (98805576993544) true = box23860_5_gram17_right := by decide +kernel

private def box23860_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram17_left.bind (run row23860Orientation.signs 32 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a994a7738597a4975374537532324074a994a7738597a4975374534253753273857532954194b0324073854253753243514051953191b0b9607385753254b1b051))).map Grid.toRows)
private def box23860_5_gram18_run0 : Option (Grid 12) := box23860_5_gram18_run0Rows.map Grid.ofRows
private theorem box23860_5_gram18_run0_eq : (box23860_5_gram17_left.bind (run row23860Orientation.signs 32 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a994a7738597a4975374537532324074a994a7738597a4975374534253753273857532954194b0324073854253753243514051953191b0b9607385753254b1b051)) = box23860_5_gram18_run0 := by decide +kernel

private def box23860_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram18_run0.bind (run row23860Orientation.signs 20 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a9))).map Grid.toRows)
private def box23860_5_gram18_run32 : Option (Grid 12) := box23860_5_gram18_run32Rows.map Grid.ofRows
private theorem box23860_5_gram18_run32_eq : (box23860_5_gram18_run0.bind (run row23860Orientation.signs 20 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a9)) = box23860_5_gram18_run32 := by decide +kernel

private theorem box23860_5_gram18_run : box23860_5_gram17_left.bind (run row23860Orientation.signs 52 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a994a7738597a4975374537532324074a994a7738597a4975374534253753273857532954194b0324073854253753243514051953191b0b9607385753254b1b051) = box23860_5_gram18_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a994a7738597a4975374537532324074a994a7738597a4975374534253753273857532954194b0324073854253753243514051953191b0b9607385753254b1b051 box23860_5_gram18_run0_eq (box23860_5_gram18_run32_eq)

def box23860_5_gram18 : Tree 12 := .close 52 0x4397739597a49573975374537543734274a994a797a4975374a994a7738597a497537453753274a994a7738597a4975374537532324074a994a7738597a4975374534253753273857532954194b0324073854253753243514051953191b0b9607385753254b1b051
private theorem box23860_5_gram18_checked : box23860_5_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram18_run (by decide +kernel)

private def box23860_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram17_right.bind (run row23860Orientation.signs 17 0x738575327385a5b4a394ba64753294b064b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_5_gram19_run0 : Option (Grid 12) := box23860_5_gram19_run0Rows.map Grid.ofRows
private theorem box23860_5_gram19_run0_eq : (box23860_5_gram17_right.bind (run row23860Orientation.signs 17 0x738575327385a5b4a394ba64753294b064b0324042534351405191b0b96054b1b051)) = box23860_5_gram19_run0 := by decide +kernel

private theorem box23860_5_gram19_run : box23860_5_gram17_right.bind (run row23860Orientation.signs 17 0x738575327385a5b4a394ba64753294b064b0324042534351405191b0b96054b1b051) = box23860_5_gram19_run0 :=
  box23860_5_gram19_run0_eq

private def box23860_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram19_run0 0 0 0 5 (194565107643089) false).map Grid.toRows)
private def box23860_5_gram19_left : Option (Grid 12) := box23860_5_gram19_leftRows.map Grid.ofRows
private theorem box23860_5_gram19_left_eq : splitChild? row23860Orientation.signs box23860_5_gram19_run0 0 0 0 5 (194565107643089) false = box23860_5_gram19_left := by decide +kernel

private def box23860_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram19_run0 0 0 0 5 (194565107643089) true).map Grid.toRows)
private def box23860_5_gram19_right : Option (Grid 12) := box23860_5_gram19_rightRows.map Grid.ofRows
private theorem box23860_5_gram19_right_eq : splitChild? row23860Orientation.signs box23860_5_gram19_run0 0 0 0 5 (194565107643089) true = box23860_5_gram19_right := by decide +kernel

private def box23860_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram19_left.bind (run row23860Orientation.signs 32 0x938797857385987597a473a4a39498b3745395437532954194b091b0b960b340321074a943a994a77385a37597a497537453a543956260527532b3514351b05140519531923132502150654095305310))).map Grid.toRows)
private def box23860_5_gram20_run0 : Option (Grid 12) := box23860_5_gram20_run0Rows.map Grid.ofRows
private theorem box23860_5_gram20_run0_eq : (box23860_5_gram19_left.bind (run row23860Orientation.signs 32 0x938797857385987597a473a4a39498b3745395437532954194b091b0b960b340321074a943a994a77385a37597a497537453a543956260527532b3514351b05140519531923132502150654095305310)) = box23860_5_gram20_run0 := by decide +kernel

private def box23860_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram20_run0.bind (run row23860Orientation.signs 8 0x938797857385987597a473a4a39498b3))).map Grid.toRows)
private def box23860_5_gram20_run32 : Option (Grid 12) := box23860_5_gram20_run32Rows.map Grid.ofRows
private theorem box23860_5_gram20_run32_eq : (box23860_5_gram20_run0.bind (run row23860Orientation.signs 8 0x938797857385987597a473a4a39498b3)) = box23860_5_gram20_run32 := by decide +kernel

private theorem box23860_5_gram20_run : box23860_5_gram19_left.bind (run row23860Orientation.signs 40 0x938797857385987597a473a4a39498b3745395437532954194b091b0b960b340321074a943a994a77385a37597a497537453a543956260527532b3514351b05140519531923132502150654095305310) = box23860_5_gram20_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x938797857385987597a473a4a39498b3745395437532954194b091b0b960b340321074a943a994a77385a37597a497537453a543956260527532b3514351b05140519531923132502150654095305310 box23860_5_gram20_run0_eq (box23860_5_gram20_run32_eq)

def box23860_5_gram20 : Tree 12 := .close 40 0x938797857385987597a473a4a39498b3745395437532954194b091b0b960b340321074a943a994a77385a37597a497537453a543956260527532b3514351b05140519531923132502150654095305310
private theorem box23860_5_gram20_checked : box23860_5_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box23860_5_gram20_run (by decide +kernel)

private def box23860_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_gram19_right.bind (run row23860Orientation.signs 13 0x437274a994a7978597a498b3745342539543b351435195315310))).map Grid.toRows)
private def box23860_5_gram21_run0 : Option (Grid 12) := box23860_5_gram21_run0Rows.map Grid.ofRows
private theorem box23860_5_gram21_run0_eq : (box23860_5_gram19_right.bind (run row23860Orientation.signs 13 0x437274a994a7978597a498b3745342539543b351435195315310)) = box23860_5_gram21_run0 := by decide +kernel

private theorem box23860_5_gram21_run : box23860_5_gram19_right.bind (run row23860Orientation.signs 13 0x437274a994a7978597a498b3745342539543b351435195315310) = box23860_5_gram21_run0 :=
  box23860_5_gram21_run0_eq

def box23860_5_gram21 : Tree 12 := .close 13 0x437274a994a7978597a498b3745342539543b351435195315310
private theorem box23860_5_gram21_checked : box23860_5_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_5_gram21_run (by decide +kernel)

def box23860_5_gram19 : Tree 12 := .split 17 0x738575327385a5b4a394ba64753294b064b0324042534351405191b0b96054b1b051 0 5 (194565107643089) box23860_5_gram20 box23860_5_gram21
private theorem box23860_5_gram19_checked : box23860_5_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram19_run box23860_5_gram19_left_eq box23860_5_gram19_right_eq box23860_5_gram20_checked box23860_5_gram21_checked

def box23860_5_gram17 : Tree 12 := .split 11 0x73857532321073852153753232102153215095305310 1 11 (98805576993544) box23860_5_gram18 box23860_5_gram19
private theorem box23860_5_gram17_checked : box23860_5_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram17_run box23860_5_gram17_left_eq box23860_5_gram17_right_eq box23860_5_gram18_checked box23860_5_gram19_checked

def box23860_5_gram13 : Tree 12 := .split 3 0x4381845154b1 0 5 (184234024426866) box23860_5_gram14 box23860_5_gram17
private theorem box23860_5_gram13_checked : box23860_5_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram13_run box23860_5_gram13_left_eq box23860_5_gram13_right_eq box23860_5_gram14_checked box23860_5_gram17_checked

def box23860_5_gram5 : Tree 12 := .split 1 0x4251 1 11 (87017731008459) box23860_5_gram6 box23860_5_gram13
private theorem box23860_5_gram5_checked : box23860_5_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram5_run box23860_5_gram5_left_eq box23860_5_gram5_right_eq box23860_5_gram6_checked box23860_5_gram13_checked

def box23860_5_gram3 : Tree 12 := .split 3 0x4381845154b1 0 5 (163571857994420) box23860_5_gram4 box23860_5_gram5
private theorem box23860_5_gram3_checked : box23860_5_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_5_gram3_run box23860_5_gram3_left_eq box23860_5_gram3_right_eq box23860_5_gram4_checked box23860_5_gram5_checked

def box23860_5_gram1 : Tree 12 := .split 30 0x738575327385753273857532738575327385753250212130321073852153213032102153753221303210738521537532213032107385215321303210 1 11 (63442039038289) box23860_5_gram2 box23860_5_gram3
theorem box23860_5_gram1_checked : box23860_5_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_5_gram1_run box23860_5_gram1_left_eq box23860_5_gram1_right_eq box23860_5_gram2_checked box23860_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
