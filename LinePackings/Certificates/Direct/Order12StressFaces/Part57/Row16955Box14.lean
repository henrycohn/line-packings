module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box16955_14_start : Option (Grid 12) := box16955_14_startRows.map Grid.ofRows
private theorem box16955_14_start_eq : (some (angleStart row16955Pattern row16955Cuts (209329421742506, 209698857649439))) = box16955_14_start := by decide +kernel

private def box16955_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_start.bind (run row16955Orientation.signs 9 0x402121408597a8b6b2a66542514250424021))).map Grid.toRows)
private def box16955_14_gram0_run0 : Option (Grid 12) := box16955_14_gram0_run0Rows.map Grid.ofRows
private theorem box16955_14_gram0_run0_eq : (box16955_14_start.bind (run row16955Orientation.signs 9 0x402121408597a8b6b2a66542514250424021)) = box16955_14_gram0_run0 := by decide +kernel

private theorem box16955_14_gram0_run : box16955_14_start.bind (run row16955Orientation.signs 9 0x402121408597a8b6b2a66542514250424021) = box16955_14_gram0_run0 :=
  box16955_14_gram0_run0_eq

private def box16955_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram0_run0 0 0 0 4 (70909893250011) false).map Grid.toRows)
private def box16955_14_gram0_left : Option (Grid 12) := box16955_14_gram0_leftRows.map Grid.ofRows
private theorem box16955_14_gram0_left_eq : splitChild? row16955Orientation.signs box16955_14_gram0_run0 0 0 0 4 (70909893250011) false = box16955_14_gram0_left := by decide +kernel

private def box16955_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram0_run0 0 0 0 4 (70909893250011) true).map Grid.toRows)
private def box16955_14_gram0_right : Option (Grid 12) := box16955_14_gram0_rightRows.map Grid.ofRows
private theorem box16955_14_gram0_right_eq : splitChild? row16955Orientation.signs box16955_14_gram0_run0 0 0 0 4 (70909893250011) true = box16955_14_gram0_right := by decide +kernel

private def box16955_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram0_left.bind (run row16955Orientation.signs 1 0x7064))).map Grid.toRows)
private def box16955_14_gram1_run0 : Option (Grid 12) := box16955_14_gram1_run0Rows.map Grid.ofRows
private theorem box16955_14_gram1_run0_eq : (box16955_14_gram0_left.bind (run row16955Orientation.signs 1 0x7064)) = box16955_14_gram1_run0 := by decide +kernel

private theorem box16955_14_gram1_run : box16955_14_gram0_left.bind (run row16955Orientation.signs 1 0x7064) = box16955_14_gram1_run0 :=
  box16955_14_gram1_run0_eq

private def box16955_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram1_run0 0 0 0 4 (50393132601806) false).map Grid.toRows)
private def box16955_14_gram1_left : Option (Grid 12) := box16955_14_gram1_leftRows.map Grid.ofRows
private theorem box16955_14_gram1_left_eq : splitChild? row16955Orientation.signs box16955_14_gram1_run0 0 0 0 4 (50393132601806) false = box16955_14_gram1_left := by decide +kernel

private def box16955_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram1_run0 0 0 0 4 (50393132601806) true).map Grid.toRows)
private def box16955_14_gram1_right : Option (Grid 12) := box16955_14_gram1_rightRows.map Grid.ofRows
private theorem box16955_14_gram1_right_eq : splitChild? row16955Orientation.signs box16955_14_gram1_run0 0 0 0 4 (50393132601806) true = box16955_14_gram1_right := by decide +kernel

private def box16955_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram1_left.bind (run row16955Orientation.signs 7 0x807165909460b096509660727042))).map Grid.toRows)
private def box16955_14_gram2_run0 : Option (Grid 12) := box16955_14_gram2_run0Rows.map Grid.ofRows
private theorem box16955_14_gram2_run0_eq : (box16955_14_gram1_left.bind (run row16955Orientation.signs 7 0x807165909460b096509660727042)) = box16955_14_gram2_run0 := by decide +kernel

private theorem box16955_14_gram2_run : box16955_14_gram1_left.bind (run row16955Orientation.signs 7 0x807165909460b096509660727042) = box16955_14_gram2_run0 :=
  box16955_14_gram2_run0_eq

private def box16955_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram2_run0 0 0 0 4 (40134752277704) false).map Grid.toRows)
private def box16955_14_gram2_left : Option (Grid 12) := box16955_14_gram2_leftRows.map Grid.ofRows
private theorem box16955_14_gram2_left_eq : splitChild? row16955Orientation.signs box16955_14_gram2_run0 0 0 0 4 (40134752277704) false = box16955_14_gram2_left := by decide +kernel

private def box16955_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram2_run0 0 0 0 4 (40134752277704) true).map Grid.toRows)
private def box16955_14_gram2_right : Option (Grid 12) := box16955_14_gram2_rightRows.map Grid.ofRows
private theorem box16955_14_gram2_right_eq : splitChild? row16955Orientation.signs box16955_14_gram2_run0 0 0 0 4 (40134752277704) true = box16955_14_gram2_right := by decide +kernel

private def box16955_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram2_left.bind (run row16955Orientation.signs 32 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b49094609260b2959043b042b490b56094609260b086b295b065b0839043946092609240b5a65096b386904380726072654270425432827194606340324021404310))).map Grid.toRows)
private def box16955_14_gram3_run0 : Option (Grid 12) := box16955_14_gram3_run0Rows.map Grid.ofRows
private theorem box16955_14_gram3_run0_eq : (box16955_14_gram2_left.bind (run row16955Orientation.signs 32 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b49094609260b2959043b042b490b56094609260b086b295b065b0839043946092609240b5a65096b386904380726072654270425432827194606340324021404310)) = box16955_14_gram3_run0 := by decide +kernel

private def box16955_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram3_run0.bind (run row16955Orientation.signs 32 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b490))).map Grid.toRows)
private def box16955_14_gram3_run32 : Option (Grid 12) := box16955_14_gram3_run32Rows.map Grid.ofRows
private theorem box16955_14_gram3_run32_eq : (box16955_14_gram3_run0.bind (run row16955Orientation.signs 32 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b490)) = box16955_14_gram3_run32 := by decide +kernel

private def box16955_14_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram3_run32.bind (run row16955Orientation.signs 32 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b460))).map Grid.toRows)
private def box16955_14_gram3_run64 : Option (Grid 12) := box16955_14_gram3_run64Rows.map Grid.ofRows
private theorem box16955_14_gram3_run64_eq : (box16955_14_gram3_run32.bind (run row16955Orientation.signs 32 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b460)) = box16955_14_gram3_run64 := by decide +kernel

private def box16955_14_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram3_run64.bind (run row16955Orientation.signs 12 0x54ba82b6b086b690b490b560b240b086b29580726542b042))).map Grid.toRows)
private def box16955_14_gram3_run96 : Option (Grid 12) := box16955_14_gram3_run96Rows.map Grid.ofRows
private theorem box16955_14_gram3_run96_eq : (box16955_14_gram3_run64.bind (run row16955Orientation.signs 12 0x54ba82b6b086b690b490b560b240b086b29580726542b042)) = box16955_14_gram3_run96 := by decide +kernel

private theorem box16955_14_gram3_run : box16955_14_gram2_left.bind (run row16955Orientation.signs 108 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b49094609260b2959043b042b490b56094609260b086b295b065b0839043946092609240b5a65096b386904380726072654270425432827194606340324021404310) = box16955_14_gram3_run96 :=
  run_from_eq row16955Orientation.signs 32 76 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b49094609260b2959043b042b490b56094609260b086b295b065b0839043946092609240b5a65096b386904380726072654270425432827194606340324021404310 box16955_14_gram3_run0_eq (run_from_eq row16955Orientation.signs 32 44 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b490 box16955_14_gram3_run32_eq (run_from_eq row16955Orientation.signs 32 12 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b460 box16955_14_gram3_run64_eq (box16955_14_gram3_run96_eq)))

private def box16955_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram3_run96 0 0 0 4 (35005562115653) false).map Grid.toRows)
private def box16955_14_gram3_left : Option (Grid 12) := box16955_14_gram3_leftRows.map Grid.ofRows
private theorem box16955_14_gram3_left_eq : splitChild? row16955Orientation.signs box16955_14_gram3_run96 0 0 0 4 (35005562115653) false = box16955_14_gram3_left := by decide +kernel

private def box16955_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram3_run96 0 0 0 4 (35005562115653) true).map Grid.toRows)
private def box16955_14_gram3_right : Option (Grid 12) := box16955_14_gram3_rightRows.map Grid.ofRows
private theorem box16955_14_gram3_right_eq : splitChild? row16955Orientation.signs box16955_14_gram3_run96 0 0 0 4 (35005562115653) true = box16955_14_gram3_right := by decide +kernel

private def box16955_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram3_left.bind (run row16955Orientation.signs 32 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b4909760b560b4609460a1407140614054ba50b982b6b086b2959043807260726142b042a042704250428271b690b490b560b4609460b24092407140614021404310))).map Grid.toRows)
private def box16955_14_gram4_run0 : Option (Grid 12) := box16955_14_gram4_run0Rows.map Grid.ofRows
private theorem box16955_14_gram4_run0_eq : (box16955_14_gram3_left.bind (run row16955Orientation.signs 32 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b4909760b560b4609460a1407140614054ba50b982b6b086b2959043807260726142b042a042704250428271b690b490b560b4609460b24092407140614021404310)) = box16955_14_gram4_run0 := by decide +kernel

private def box16955_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram4_run0.bind (run row16955Orientation.signs 32 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b490))).map Grid.toRows)
private def box16955_14_gram4_run32 : Option (Grid 12) := box16955_14_gram4_run32Rows.map Grid.ofRows
private theorem box16955_14_gram4_run32_eq : (box16955_14_gram4_run0.bind (run row16955Orientation.signs 32 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b490)) = box16955_14_gram4_run32 := by decide +kernel

private def box16955_14_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram4_run32.bind (run row16955Orientation.signs 2 0x70b880b7))).map Grid.toRows)
private def box16955_14_gram4_run64 : Option (Grid 12) := box16955_14_gram4_run64Rows.map Grid.ofRows
private theorem box16955_14_gram4_run64_eq : (box16955_14_gram4_run32.bind (run row16955Orientation.signs 2 0x70b880b7)) = box16955_14_gram4_run64 := by decide +kernel

private theorem box16955_14_gram4_run : box16955_14_gram3_left.bind (run row16955Orientation.signs 66 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b4909760b560b4609460a1407140614054ba50b982b6b086b2959043807260726142b042a042704250428271b690b490b560b4609460b24092407140614021404310) = box16955_14_gram4_run64 :=
  run_from_eq row16955Orientation.signs 32 34 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b4909760b560b4609460a1407140614054ba50b982b6b086b2959043807260726142b042a042704250428271b690b490b560b4609460b24092407140614021404310 box16955_14_gram4_run0_eq (run_from_eq row16955Orientation.signs 32 2 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b490 box16955_14_gram4_run32_eq (box16955_14_gram4_run64_eq))

def box16955_14_gram4 : Tree 12 := .close 66 0x70b880b7b795b09590549043b562756265425042b781b69097609460b26054ba50b95497b187b286b086b795b295b1a49043807275626542b04286718271b690b590b4909760b560b4609460a1407140614054ba50b982b6b086b2959043807260726142b042a042704250428271b690b490b560b4609460b24092407140614021404310
private theorem box16955_14_gram4_checked : box16955_14_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box16955_14_gram4_run (by decide +kernel)

private def box16955_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram3_right.bind (run row16955Orientation.signs 20 0x804384b2b48284328271b490946082b6b2957164924390436142b042924032406140214084304310))).map Grid.toRows)
private def box16955_14_gram5_run0 : Option (Grid 12) := box16955_14_gram5_run0Rows.map Grid.ofRows
private theorem box16955_14_gram5_run0_eq : (box16955_14_gram3_right.bind (run row16955Orientation.signs 20 0x804384b2b48284328271b490946082b6b2957164924390436142b042924032406140214084304310)) = box16955_14_gram5_run0 := by decide +kernel

private theorem box16955_14_gram5_run : box16955_14_gram3_right.bind (run row16955Orientation.signs 20 0x804384b2b48284328271b490946082b6b2957164924390436142b042924032406140214084304310) = box16955_14_gram5_run0 :=
  box16955_14_gram5_run0_eq

def box16955_14_gram5 : Tree 12 := .close 20 0x804384b2b48284328271b490946082b6b2957164924390436142b042924032406140214084304310
private theorem box16955_14_gram5_checked : box16955_14_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box16955_14_gram5_run (by decide +kernel)

def box16955_14_gram3 : Tree 12 := .split 108 0x54ba82b6b086b690b490b560b240b086b29580726542b042504254ba82b6b690b490b560b460b240b086b29580726542b0425042b690926054bab560b460946082b6b086b295904380726542b0425042b690b490b560b4609460b24054ba82b6b086b295b59490436542b0425042b690b490b46094609260b24054bab086b295b5949043b042b690b490b4609460b295b5949043b042b49094609260b2959043b042b490b56094609260b086b295b065b0839043946092609240b5a65096b386904380726072654270425432827194606340324021404310 0 4 (35005562115653) box16955_14_gram4 box16955_14_gram5
private theorem box16955_14_gram3_checked : box16955_14_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box16955_14_gram3_run box16955_14_gram3_left_eq box16955_14_gram3_right_eq box16955_14_gram4_checked box16955_14_gram5_checked

private def box16955_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram2_right.bind (run row16955Orientation.signs 32 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b5639043b3429871b4909760946092606340914061405096b295b0657164b0838073b563924391439043617260727342704294606340924032407140614021404310))).map Grid.toRows)
private def box16955_14_gram6_run0 : Option (Grid 12) := box16955_14_gram6_run0Rows.map Grid.ofRows
private theorem box16955_14_gram6_run0_eq : (box16955_14_gram2_right.bind (run row16955Orientation.signs 32 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b5639043b3429871b4909760946092606340914061405096b295b0657164b0838073b563924391439043617260727342704294606340924032407140614021404310)) = box16955_14_gram6_run0 := by decide +kernel

private def box16955_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram6_run0.bind (run row16955Orientation.signs 29 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b563))).map Grid.toRows)
private def box16955_14_gram6_run32 : Option (Grid 12) := box16955_14_gram6_run32Rows.map Grid.ofRows
private theorem box16955_14_gram6_run32_eq : (box16955_14_gram6_run0.bind (run row16955Orientation.signs 29 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b563)) = box16955_14_gram6_run32 := by decide +kernel

private theorem box16955_14_gram6_run : box16955_14_gram2_right.bind (run row16955Orientation.signs 61 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b5639043b3429871b4909760946092606340914061405096b295b0657164b0838073b563924391439043617260727342704294606340924032407140614021404310) = box16955_14_gram6_run32 :=
  run_from_eq row16955Orientation.signs 32 29 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b5639043b3429871b4909760946092606340914061405096b295b0657164b0838073b563924391439043617260727342704294606340924032407140614021404310 box16955_14_gram6_run0_eq (box16955_14_gram6_run32_eq)

def box16955_14_gram6 : Tree 12 := .close 61 0x824384b2b48284728432b490946082b6b286b295b583b283904385626542b342b0428271b49094609260924085b95497b295b0657164b083b5639043b3429871b4909760946092606340914061405096b295b0657164b0838073b563924391439043617260727342704294606340924032407140614021404310
private theorem box16955_14_gram6_checked : box16955_14_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_14_gram6_run (by decide +kernel)

def box16955_14_gram2 : Tree 12 := .split 7 0x807165909460b096509660727042 0 4 (40134752277704) box16955_14_gram3 box16955_14_gram6
private theorem box16955_14_gram2_checked : box16955_14_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_14_gram2_run box16955_14_gram2_left_eq box16955_14_gram2_right_eq box16955_14_gram3_checked box16955_14_gram6_checked

private def box16955_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram1_right.bind (run row16955Orientation.signs 19 0xb2957164b493b563904361426590946092606340b397b0969254617260727042504221404310))).map Grid.toRows)
private def box16955_14_gram7_run0 : Option (Grid 12) := box16955_14_gram7_run0Rows.map Grid.ofRows
private theorem box16955_14_gram7_run0_eq : (box16955_14_gram1_right.bind (run row16955Orientation.signs 19 0xb2957164b493b563904361426590946092606340b397b0969254617260727042504221404310)) = box16955_14_gram7_run0 := by decide +kernel

private theorem box16955_14_gram7_run : box16955_14_gram1_right.bind (run row16955Orientation.signs 19 0xb2957164b493b563904361426590946092606340b397b0969254617260727042504221404310) = box16955_14_gram7_run0 :=
  box16955_14_gram7_run0_eq

private def box16955_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram7_run0 0 0 0 4 (60651512925908) false).map Grid.toRows)
private def box16955_14_gram7_left : Option (Grid 12) := box16955_14_gram7_leftRows.map Grid.ofRows
private theorem box16955_14_gram7_left_eq : splitChild? row16955Orientation.signs box16955_14_gram7_run0 0 0 0 4 (60651512925908) false = box16955_14_gram7_left := by decide +kernel

private def box16955_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_14_gram7_run0 0 0 0 4 (60651512925908) true).map Grid.toRows)
private def box16955_14_gram7_right : Option (Grid 12) := box16955_14_gram7_rightRows.map Grid.ofRows
private theorem box16955_14_gram7_right_eq : splitChild? row16955Orientation.signs box16955_14_gram7_run0 0 0 0 4 (60651512925908) true = box16955_14_gram7_right := by decide +kernel

private def box16955_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram7_left.bind (run row16955Orientation.signs 28 0x32b8b397b795b295924382719760b560946092605096b0867164b08380739043807260727562734261427042813282719460324021404310))).map Grid.toRows)
private def box16955_14_gram8_run0 : Option (Grid 12) := box16955_14_gram8_run0Rows.map Grid.ofRows
private theorem box16955_14_gram8_run0_eq : (box16955_14_gram7_left.bind (run row16955Orientation.signs 28 0x32b8b397b795b295924382719760b560946092605096b0867164b08380739043807260727562734261427042813282719460324021404310)) = box16955_14_gram8_run0 := by decide +kernel

private theorem box16955_14_gram8_run : box16955_14_gram7_left.bind (run row16955Orientation.signs 28 0x32b8b397b795b295924382719760b560946092605096b0867164b08380739043807260727562734261427042813282719460324021404310) = box16955_14_gram8_run0 :=
  box16955_14_gram8_run0_eq

def box16955_14_gram8 : Tree 12 := .close 28 0x32b8b397b795b295924382719760b560946092605096b0867164b08380739043807260727562734261427042813282719460324021404310
private theorem box16955_14_gram8_checked : box16955_14_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box16955_14_gram8_run (by decide +kernel)

private def box16955_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram7_right.bind (run row16955Orientation.signs 31 0x84b2b482843284718271b460b240b487b086b795b2957164b493b283b0838073b56392437562b34273426342614284328132827197609460324021404310))).map Grid.toRows)
private def box16955_14_gram9_run0 : Option (Grid 12) := box16955_14_gram9_run0Rows.map Grid.ofRows
private theorem box16955_14_gram9_run0_eq : (box16955_14_gram7_right.bind (run row16955Orientation.signs 31 0x84b2b482843284718271b460b240b487b086b795b2957164b493b283b0838073b56392437562b34273426342614284328132827197609460324021404310)) = box16955_14_gram9_run0 := by decide +kernel

private theorem box16955_14_gram9_run : box16955_14_gram7_right.bind (run row16955Orientation.signs 31 0x84b2b482843284718271b460b240b487b086b795b2957164b493b283b0838073b56392437562b34273426342614284328132827197609460324021404310) = box16955_14_gram9_run0 :=
  box16955_14_gram9_run0_eq

def box16955_14_gram9 : Tree 12 := .close 31 0x84b2b482843284718271b460b240b487b086b795b2957164b493b283b0838073b56392437562b34273426342614284328132827197609460324021404310
private theorem box16955_14_gram9_checked : box16955_14_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box16955_14_gram9_run (by decide +kernel)

def box16955_14_gram7 : Tree 12 := .split 19 0xb2957164b493b563904361426590946092606340b397b0969254617260727042504221404310 0 4 (60651512925908) box16955_14_gram8 box16955_14_gram9
private theorem box16955_14_gram7_checked : box16955_14_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_14_gram7_run box16955_14_gram7_left_eq box16955_14_gram7_right_eq box16955_14_gram8_checked box16955_14_gram9_checked

def box16955_14_gram1 : Tree 12 := .split 1 0x7064 0 4 (50393132601806) box16955_14_gram2 box16955_14_gram7
private theorem box16955_14_gram1_checked : box16955_14_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_14_gram1_run box16955_14_gram1_left_eq box16955_14_gram1_right_eq box16955_14_gram2_checked box16955_14_gram7_checked

private def box16955_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram0_right.bind (run row16955Orientation.signs 32 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b56390436072756294626142704240216590976063402140431040212140b39751977364926470426042402191402140431070649254945391436172604250429231402194606340324021404310))).map Grid.toRows)
private def box16955_14_gram10_run0 : Option (Grid 12) := box16955_14_gram10_run0Rows.map Grid.ofRows
private theorem box16955_14_gram10_run0_eq : (box16955_14_gram0_right.bind (run row16955Orientation.signs 32 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b56390436072756294626142704240216590976063402140431040212140b39751977364926470426042402191402140431070649254945391436172604250429231402194606340324021404310)) = box16955_14_gram10_run0 := by decide +kernel

private def box16955_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram10_run0.bind (run row16955Orientation.signs 32 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b563904360727562946261427042))).map Grid.toRows)
private def box16955_14_gram10_run32 : Option (Grid 12) := box16955_14_gram10_run32Rows.map Grid.ofRows
private theorem box16955_14_gram10_run32_eq : (box16955_14_gram10_run0.bind (run row16955Orientation.signs 32 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b563904360727562946261427042)) = box16955_14_gram10_run32 := by decide +kernel

private def box16955_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_14_gram10_run32.bind (run row16955Orientation.signs 23 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b795))).map Grid.toRows)
private def box16955_14_gram10_run64 : Option (Grid 12) := box16955_14_gram10_run64Rows.map Grid.ofRows
private theorem box16955_14_gram10_run64_eq : (box16955_14_gram10_run32.bind (run row16955Orientation.signs 23 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b795)) = box16955_14_gram10_run64 := by decide +kernel

private theorem box16955_14_gram10_run : box16955_14_gram0_right.bind (run row16955Orientation.signs 87 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b56390436072756294626142704240216590976063402140431040212140b39751977364926470426042402191402140431070649254945391436172604250429231402194606340324021404310) = box16955_14_gram10_run64 :=
  run_from_eq row16955Orientation.signs 32 55 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b56390436072756294626142704240216590976063402140431040212140b39751977364926470426042402191402140431070649254945391436172604250429231402194606340324021404310 box16955_14_gram10_run0_eq (run_from_eq row16955Orientation.signs 32 23 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b563904360727562946261427042 box16955_14_gram10_run32_eq (box16955_14_gram10_run64_eq))

def box16955_14_gram10 : Tree 12 := .close 87 0x307173b8b397b721b182b142b421b187b186b795b295b193b58385bab397b795b493b583b283321085bab397b7959175736492647164b56375629462614285718271659051709760946063403240914021404310b3975096b795736492647164b56390436072756294626142704240216590976063402140431040212140b39751977364926470426042402191402140431070649254945391436172604250429231402194606340324021404310
private theorem box16955_14_gram10_checked : box16955_14_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box16955_14_gram10_run (by decide +kernel)

def box16955_14_gram0 : Tree 12 := .split 9 0x402121408597a8b6b2a66542514250424021 0 4 (70909893250011) box16955_14_gram1 box16955_14_gram10
private theorem box16955_14_gram0_checked : box16955_14_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_14_start = true :=
  Tree.checkToFrom_split_eq box16955_14_gram0_run box16955_14_gram0_left_eq box16955_14_gram0_right_eq box16955_14_gram1_checked box16955_14_gram10_checked

def box16955_14 : CoherenceTree 12 := .box box16955_14_gram0

theorem box16955_14_checked : box16955_14.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box16955_14_gram0)
    box16955_14_start_eq box16955_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
