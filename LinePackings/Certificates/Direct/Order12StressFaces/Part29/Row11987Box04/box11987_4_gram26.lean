module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.Bounds

/-! # Gram checks for row 11987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram0_right.bind (run row11987Orientation.signs 3 0xb085a0856052))).map Grid.toRows)
private def box11987_4_gram26_run0 : Option (Grid 12) := box11987_4_gram26_run0Rows.map Grid.ofRows
private theorem box11987_4_gram26_run0_eq : (box11987_4_gram0_right.bind (run row11987Orientation.signs 3 0xb085a0856052)) = box11987_4_gram26_run0 := by decide +kernel

private theorem box11987_4_gram26_run : box11987_4_gram0_right.bind (run row11987Orientation.signs 3 0xb085a0856052) = box11987_4_gram26_run0 :=
  box11987_4_gram26_run0_eq

private def box11987_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram26_run0 0 0 0 7 (76343521976153) false).map Grid.toRows)
private def box11987_4_gram26_left : Option (Grid 12) := box11987_4_gram26_leftRows.map Grid.ofRows
private theorem box11987_4_gram26_left_eq : splitChild? row11987Orientation.signs box11987_4_gram26_run0 0 0 0 7 (76343521976153) false = box11987_4_gram26_left := by decide +kernel

private def box11987_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram26_run0 0 0 0 7 (76343521976153) true).map Grid.toRows)
private def box11987_4_gram26_right : Option (Grid 12) := box11987_4_gram26_rightRows.map Grid.ofRows
private theorem box11987_4_gram26_right_eq : splitChild? row11987Orientation.signs box11987_4_gram26_run0 0 0 0 7 (76343521976153) true = box11987_4_gram26_right := by decide +kernel

private def box11987_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram26_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_4_gram27_run0 : Option (Grid 12) := box11987_4_gram27_run0Rows.map Grid.ofRows
private theorem box11987_4_gram27_run0_eq : (box11987_4_gram26_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_4_gram27_run0 := by decide +kernel

private theorem box11987_4_gram27_run : box11987_4_gram26_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_4_gram27_run0 :=
  box11987_4_gram27_run0_eq

private def box11987_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram27_run0 0 0 0 5 (157241923428450) false).map Grid.toRows)
private def box11987_4_gram27_left : Option (Grid 12) := box11987_4_gram27_leftRows.map Grid.ofRows
private theorem box11987_4_gram27_left_eq : splitChild? row11987Orientation.signs box11987_4_gram27_run0 0 0 0 5 (157241923428450) false = box11987_4_gram27_left := by decide +kernel

private def box11987_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram27_run0 0 0 0 5 (157241923428450) true).map Grid.toRows)
private def box11987_4_gram27_right : Option (Grid 12) := box11987_4_gram27_rightRows.map Grid.ofRows
private theorem box11987_4_gram27_right_eq : splitChild? row11987Orientation.signs box11987_4_gram27_run0 0 0 0 5 (157241923428450) true = box11987_4_gram27_right := by decide +kernel

private def box11987_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram27_left.bind (run row11987Orientation.signs 6 0xb37553405480847087535340))).map Grid.toRows)
private def box11987_4_gram28_run0 : Option (Grid 12) := box11987_4_gram28_run0Rows.map Grid.ofRows
private theorem box11987_4_gram28_run0_eq : (box11987_4_gram27_left.bind (run row11987Orientation.signs 6 0xb37553405480847087535340)) = box11987_4_gram28_run0 := by decide +kernel

private theorem box11987_4_gram28_run : box11987_4_gram27_left.bind (run row11987Orientation.signs 6 0xb37553405480847087535340) = box11987_4_gram28_run0 :=
  box11987_4_gram28_run0_eq

private def box11987_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram28_run0 0 0 0 7 (49420748858313) false).map Grid.toRows)
private def box11987_4_gram28_left : Option (Grid 12) := box11987_4_gram28_leftRows.map Grid.ofRows
private theorem box11987_4_gram28_left_eq : splitChild? row11987Orientation.signs box11987_4_gram28_run0 0 0 0 7 (49420748858313) false = box11987_4_gram28_left := by decide +kernel

private def box11987_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram28_run0 0 0 0 7 (49420748858313) true).map Grid.toRows)
private def box11987_4_gram28_right : Option (Grid 12) := box11987_4_gram28_rightRows.map Grid.ofRows
private theorem box11987_4_gram28_right_eq : splitChild? row11987Orientation.signs box11987_4_gram28_run0 0 0 0 7 (49420748858313) true = box11987_4_gram28_right := by decide +kernel

private def box11987_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram28_left.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b753b7b3755174b0547183b0738152b37054ba53b7b37551748254b0545480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730))).map Grid.toRows)
private def box11987_4_gram29_run0 : Option (Grid 12) := box11987_4_gram29_run0Rows.map Grid.ofRows
private theorem box11987_4_gram29_run0_eq : (box11987_4_gram28_left.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b753b7b3755174b0547183b0738152b37054ba53b7b37551748254b0545480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730)) = box11987_4_gram29_run0 := by decide +kernel

private def box11987_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram29_run0.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b7))).map Grid.toRows)
private def box11987_4_gram29_run32 : Option (Grid 12) := box11987_4_gram29_run32Rows.map Grid.ofRows
private theorem box11987_4_gram29_run32_eq : (box11987_4_gram29_run0.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b7)) = box11987_4_gram29_run32 := by decide +kernel

private def box11987_4_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram29_run32.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254))).map Grid.toRows)
private def box11987_4_gram29_run64 : Option (Grid 12) := box11987_4_gram29_run64Rows.map Grid.ofRows
private theorem box11987_4_gram29_run64_eq : (box11987_4_gram29_run32.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254)) = box11987_4_gram29_run64 := by decide +kernel

private def box11987_4_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram29_run64.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375))).map Grid.toRows)
private def box11987_4_gram29_run96 : Option (Grid 12) := box11987_4_gram29_run96Rows.map Grid.ofRows
private theorem box11987_4_gram29_run96_eq : (box11987_4_gram29_run64.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375)) = box11987_4_gram29_run96 := by decide +kernel

private def box11987_4_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram29_run96.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875))).map Grid.toRows)
private def box11987_4_gram29_run128 : Option (Grid 12) := box11987_4_gram29_run128Rows.map Grid.ofRows
private theorem box11987_4_gram29_run128_eq : (box11987_4_gram29_run96.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875)) = box11987_4_gram29_run128 := by decide +kernel

private def box11987_4_gram29_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram29_run128.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170))).map Grid.toRows)
private def box11987_4_gram29_run160 : Option (Grid 12) := box11987_4_gram29_run160Rows.map Grid.ofRows
private theorem box11987_4_gram29_run160_eq : (box11987_4_gram29_run128.bind (run row11987Orientation.signs 32 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170)) = box11987_4_gram29_run160 := by decide +kernel

private def box11987_4_gram29_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram29_run160.bind (run row11987Orientation.signs 21 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b0))).map Grid.toRows)
private def box11987_4_gram29_run192 : Option (Grid 12) := box11987_4_gram29_run192Rows.map Grid.ofRows
private theorem box11987_4_gram29_run192_eq : (box11987_4_gram29_run160.bind (run row11987Orientation.signs 21 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b0)) = box11987_4_gram29_run192 := by decide +kernel

private theorem box11987_4_gram29_run : box11987_4_gram28_left.bind (run row11987Orientation.signs 213 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b753b7b3755174b0547183b0738152b37054ba53b7b37551748254b0545480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730) = box11987_4_gram29_run192 :=
  run_from_eq row11987Orientation.signs 32 181 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b753b7b3755174b0547183b0738152b37054ba53b7b37551748254b0545480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730 box11987_4_gram29_run0_eq (run_from_eq row11987Orientation.signs 32 149 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b7 box11987_4_gram29_run32_eq (run_from_eq row11987Orientation.signs 32 117 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254 box11987_4_gram29_run64_eq (run_from_eq row11987Orientation.signs 32 85 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375 box11987_4_gram29_run96_eq (run_from_eq row11987Orientation.signs 32 53 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875 box11987_4_gram29_run128_eq (run_from_eq row11987Orientation.signs 32 21 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170 box11987_4_gram29_run160_eq (box11987_4_gram29_run192_eq))))))

def box11987_4_gram29 : Tree 12 := .close 213 0xb086b07680b5b87586946074b05454a3875376b260b26472b072b4627642b271427140717421432186b076b06470327021703240a3b753b760b772b642b6b276b3754375b1a4b054a183718360b281527642b271427140718231432176b05480b47084706470b3708170217053b742b6b2767285b1a45174607450748254b054a1837183b07381526052b27142714071823176b0b47084706470b37081702170321054ba53a87285b875a8758475b375b1a45174607450748254b054a1837183b073875376b281526052b27140718231b4708470647042708170217054ba53a853b7b2767285a875b375b1a45174607450748254a1837183b073875376b281526052b27140718231b47084706470b370437042708170217054ba53b7b2767285b375b1a4517450748254b054a1837183b07376b28152b27140718231b4708470b37042708170217054ba53b7b276b375b1a45174b054a1837183b0738152407176b0b470b3702170a3b753b7b3755174b0547183b0738152b37054ba53b7b37551748254b0545480b4708470b37042705340514053a8a875b054b07340715480b4708470817021708730
private theorem box11987_4_gram29_checked : box11987_4_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram29_run (by decide +kernel)

private def box11987_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram28_right.bind (run row11987Orientation.signs 20 0x647076b2b271b276b1a4b054a1835480b470a875a074b05460724271407143708170217087507130))).map Grid.toRows)
private def box11987_4_gram30_run0 : Option (Grid 12) := box11987_4_gram30_run0Rows.map Grid.ofRows
private theorem box11987_4_gram30_run0_eq : (box11987_4_gram28_right.bind (run row11987Orientation.signs 20 0x647076b2b271b276b1a4b054a1835480b470a875a074b05460724271407143708170217087507130)) = box11987_4_gram30_run0 := by decide +kernel

private theorem box11987_4_gram30_run : box11987_4_gram28_right.bind (run row11987Orientation.signs 20 0x647076b2b271b276b1a4b054a1835480b470a875a074b05460724271407143708170217087507130) = box11987_4_gram30_run0 :=
  box11987_4_gram30_run0_eq

private def box11987_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram30_run0 0 0 0 5 (134505962364496) false).map Grid.toRows)
private def box11987_4_gram30_left : Option (Grid 12) := box11987_4_gram30_leftRows.map Grid.ofRows
private theorem box11987_4_gram30_left_eq : splitChild? row11987Orientation.signs box11987_4_gram30_run0 0 0 0 5 (134505962364496) false = box11987_4_gram30_left := by decide +kernel

private def box11987_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram30_run0 0 0 0 5 (134505962364496) true).map Grid.toRows)
private def box11987_4_gram30_right : Option (Grid 12) := box11987_4_gram30_rightRows.map Grid.ofRows
private theorem box11987_4_gram30_right_eq : splitChild? row11987Orientation.signs box11987_4_gram30_run0 0 0 0 5 (134505962364496) true = box11987_4_gram30_right := by decide +kernel

private def box11987_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram30_left.bind (run row11987Orientation.signs 9 0xb37553a8a87587b5b8505340b05454808470))).map Grid.toRows)
private def box11987_4_gram31_run0 : Option (Grid 12) := box11987_4_gram31_run0Rows.map Grid.ofRows
private theorem box11987_4_gram31_run0_eq : (box11987_4_gram30_left.bind (run row11987Orientation.signs 9 0xb37553a8a87587b5b8505340b05454808470)) = box11987_4_gram31_run0 := by decide +kernel

private theorem box11987_4_gram31_run : box11987_4_gram30_left.bind (run row11987Orientation.signs 9 0xb37553a8a87587b5b8505340b05454808470) = box11987_4_gram31_run0 :=
  box11987_4_gram31_run0_eq

private def box11987_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram31_run0 0 0 0 7 (62882135417233) false).map Grid.toRows)
private def box11987_4_gram31_left : Option (Grid 12) := box11987_4_gram31_leftRows.map Grid.ofRows
private theorem box11987_4_gram31_left_eq : splitChild? row11987Orientation.signs box11987_4_gram31_run0 0 0 0 7 (62882135417233) false = box11987_4_gram31_left := by decide +kernel

private def box11987_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram31_run0 0 0 0 7 (62882135417233) true).map Grid.toRows)
private def box11987_4_gram31_right : Option (Grid 12) := box11987_4_gram31_rightRows.map Grid.ofRows
private theorem box11987_4_gram31_right_eq : splitChild? row11987Orientation.signs box11987_4_gram31_run0 0 0 0 7 (62882135417233) true = box11987_4_gram31_right := by decide +kernel

private def box11987_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram31_left.bind (run row11987Orientation.signs 11 0x42b66470b450b250b075b07376b2b271427021707130))).map Grid.toRows)
private def box11987_4_gram32_run0 : Option (Grid 12) := box11987_4_gram32_run0Rows.map Grid.ofRows
private theorem box11987_4_gram32_run0_eq : (box11987_4_gram31_left.bind (run row11987Orientation.signs 11 0x42b66470b450b250b075b07376b2b271427021707130)) = box11987_4_gram32_run0 := by decide +kernel

private theorem box11987_4_gram32_run : box11987_4_gram31_left.bind (run row11987Orientation.signs 11 0x42b66470b450b250b075b07376b2b271427021707130) = box11987_4_gram32_run0 :=
  box11987_4_gram32_run0_eq

def box11987_4_gram32 : Tree 12 := .close 11 0x42b66470b450b250b075b07376b2b271427021707130
private theorem box11987_4_gram32_checked : box11987_4_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram32_run (by decide +kernel)

private def box11987_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram31_right.bind (run row11987Orientation.signs 19 0xb296b985b28592859580b85090848254b0545480b4708470845090a480734271407121707130))).map Grid.toRows)
private def box11987_4_gram33_run0 : Option (Grid 12) := box11987_4_gram33_run0Rows.map Grid.ofRows
private theorem box11987_4_gram33_run0_eq : (box11987_4_gram31_right.bind (run row11987Orientation.signs 19 0xb296b985b28592859580b85090848254b0545480b4708470845090a480734271407121707130)) = box11987_4_gram33_run0 := by decide +kernel

private theorem box11987_4_gram33_run : box11987_4_gram31_right.bind (run row11987Orientation.signs 19 0xb296b985b28592859580b85090848254b0545480b4708470845090a480734271407121707130) = box11987_4_gram33_run0 :=
  box11987_4_gram33_run0_eq

def box11987_4_gram33 : Tree 12 := .close 19 0xb296b985b28592859580b85090848254b0545480b4708470845090a480734271407121707130
private theorem box11987_4_gram33_checked : box11987_4_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram33_run (by decide +kernel)

def box11987_4_gram31 : Tree 12 := .split 9 0xb37553a8a87587b5b8505340b05454808470 0 7 (62882135417233) box11987_4_gram32 box11987_4_gram33
private theorem box11987_4_gram31_checked : box11987_4_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram31_run box11987_4_gram31_left_eq box11987_4_gram31_right_eq box11987_4_gram32_checked box11987_4_gram33_checked

private def box11987_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram30_right.bind (run row11987Orientation.signs 32 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340))).map Grid.toRows)
private def box11987_4_gram34_run0 : Option (Grid 12) := box11987_4_gram34_run0Rows.map Grid.ofRows
private theorem box11987_4_gram34_run0_eq : (box11987_4_gram30_right.bind (run row11987Orientation.signs 32 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340)) = box11987_4_gram34_run0 := by decide +kernel

private def box11987_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram34_run0.bind (run row11987Orientation.signs 1 0xb086))).map Grid.toRows)
private def box11987_4_gram34_run32 : Option (Grid 12) := box11987_4_gram34_run32Rows.map Grid.ofRows
private theorem box11987_4_gram34_run32_eq : (box11987_4_gram34_run0.bind (run row11987Orientation.signs 1 0xb086)) = box11987_4_gram34_run32 := by decide +kernel

private theorem box11987_4_gram34_run : box11987_4_gram30_right.bind (run row11987Orientation.signs 33 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340) = box11987_4_gram34_run32 :=
  run_from_eq row11987Orientation.signs 32 1 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340 box11987_4_gram34_run0_eq (box11987_4_gram34_run32_eq)

def box11987_4_gram34 : Tree 12 := .close 33 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340
private theorem box11987_4_gram34_checked : box11987_4_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram34_run (by decide +kernel)

def box11987_4_gram30 : Tree 12 := .split 20 0x647076b2b271b276b1a4b054a1835480b470a875a074b05460724271407143708170217087507130 0 5 (134505962364496) box11987_4_gram31 box11987_4_gram34
private theorem box11987_4_gram30_checked : box11987_4_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram30_run box11987_4_gram30_left_eq box11987_4_gram30_right_eq box11987_4_gram31_checked box11987_4_gram34_checked

def box11987_4_gram28 : Tree 12 := .split 6 0xb37553405480847087535340 0 7 (49420748858313) box11987_4_gram29 box11987_4_gram30
private theorem box11987_4_gram28_checked : box11987_4_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram28_run box11987_4_gram28_left_eq box11987_4_gram28_right_eq box11987_4_gram29_checked box11987_4_gram30_checked

private def box11987_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram27_right.bind (run row11987Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11987_4_gram35_run0 : Option (Grid 12) := box11987_4_gram35_run0Rows.map Grid.ofRows
private theorem box11987_4_gram35_run0_eq : (box11987_4_gram27_right.bind (run row11987Orientation.signs 1 0x5130)) = box11987_4_gram35_run0 := by decide +kernel

private theorem box11987_4_gram35_run : box11987_4_gram27_right.bind (run row11987Orientation.signs 1 0x5130) = box11987_4_gram35_run0 :=
  box11987_4_gram35_run0_eq

def box11987_4_gram35 : Tree 12 := .close 1 0x5130
private theorem box11987_4_gram35_checked : box11987_4_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram35_run (by decide +kernel)

def box11987_4_gram27 : Tree 12 := .split 3 0x421040712170 0 5 (157241923428450) box11987_4_gram28 box11987_4_gram35
private theorem box11987_4_gram27_checked : box11987_4_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram27_run box11987_4_gram27_left_eq box11987_4_gram27_right_eq box11987_4_gram28_checked box11987_4_gram35_checked

private def box11987_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram26_right.bind (run row11987Orientation.signs 10 0x42a0a250a0b750b770a5b875a875b07550728750))).map Grid.toRows)
private def box11987_4_gram36_run0 : Option (Grid 12) := box11987_4_gram36_run0Rows.map Grid.ofRows
private theorem box11987_4_gram36_run0_eq : (box11987_4_gram26_right.bind (run row11987Orientation.signs 10 0x42a0a250a0b750b770a5b875a875b07550728750)) = box11987_4_gram36_run0 := by decide +kernel

private theorem box11987_4_gram36_run : box11987_4_gram26_right.bind (run row11987Orientation.signs 10 0x42a0a250a0b750b770a5b875a875b07550728750) = box11987_4_gram36_run0 :=
  box11987_4_gram36_run0_eq

private def box11987_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram36_run0 0 0 0 5 (131840035407475) false).map Grid.toRows)
private def box11987_4_gram36_left : Option (Grid 12) := box11987_4_gram36_leftRows.map Grid.ofRows
private theorem box11987_4_gram36_left_eq : splitChild? row11987Orientation.signs box11987_4_gram36_run0 0 0 0 5 (131840035407475) false = box11987_4_gram36_left := by decide +kernel

private def box11987_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram36_run0 0 0 0 5 (131840035407475) true).map Grid.toRows)
private def box11987_4_gram36_right : Option (Grid 12) := box11987_4_gram36_rightRows.map Grid.ofRows
private theorem box11987_4_gram36_right_eq : splitChild? row11987Orientation.signs box11987_4_gram36_run0 0 0 0 5 (131840035407475) true = box11987_4_gram36_right := by decide +kernel

private def box11987_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram36_left.bind (run row11987Orientation.signs 14 0x90a4a9808450431090a4807376b24071a2507130a0b7b27670a5b250))).map Grid.toRows)
private def box11987_4_gram37_run0 : Option (Grid 12) := box11987_4_gram37_run0Rows.map Grid.ofRows
private theorem box11987_4_gram37_run0_eq : (box11987_4_gram36_left.bind (run row11987Orientation.signs 14 0x90a4a9808450431090a4807376b24071a2507130a0b7b27670a5b250)) = box11987_4_gram37_run0 := by decide +kernel

private theorem box11987_4_gram37_run : box11987_4_gram36_left.bind (run row11987Orientation.signs 14 0x90a4a9808450431090a4807376b24071a2507130a0b7b27670a5b250) = box11987_4_gram37_run0 :=
  box11987_4_gram37_run0_eq

private def box11987_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram37_run0 0 0 0 7 (91775993041066) false).map Grid.toRows)
private def box11987_4_gram37_left : Option (Grid 12) := box11987_4_gram37_leftRows.map Grid.ofRows
private theorem box11987_4_gram37_left_eq : splitChild? row11987Orientation.signs box11987_4_gram37_run0 0 0 0 7 (91775993041066) false = box11987_4_gram37_left := by decide +kernel

private def box11987_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_4_gram37_run0 0 0 0 7 (91775993041066) true).map Grid.toRows)
private def box11987_4_gram37_right : Option (Grid 12) := box11987_4_gram37_rightRows.map Grid.ofRows
private theorem box11987_4_gram37_right_eq : splitChild? row11987Orientation.signs box11987_4_gram37_run0 0 0 0 7 (91775993041066) true = box11987_4_gram37_right := by decide +kernel

private def box11987_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram37_left.bind (run row11987Orientation.signs 23 0xb296b985b2859243958043708250431042b6b2859384908482a3807342714071b470847064704370327021707130))).map Grid.toRows)
private def box11987_4_gram38_run0 : Option (Grid 12) := box11987_4_gram38_run0Rows.map Grid.ofRows
private theorem box11987_4_gram38_run0_eq : (box11987_4_gram37_left.bind (run row11987Orientation.signs 23 0xb296b985b2859243958043708250431042b6b2859384908482a3807342714071b470847064704370327021707130)) = box11987_4_gram38_run0 := by decide +kernel

private theorem box11987_4_gram38_run : box11987_4_gram37_left.bind (run row11987Orientation.signs 23 0xb296b985b2859243958043708250431042b6b2859384908482a3807342714071b470847064704370327021707130) = box11987_4_gram38_run0 :=
  box11987_4_gram38_run0_eq

def box11987_4_gram38 : Tree 12 := .close 23 0xb296b985b2859243958043708250431042b6b2859384908482a3807342714071b470847064704370327021707130
private theorem box11987_4_gram38_checked : box11987_4_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box11987_4_gram38_run (by decide +kernel)

private def box11987_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram37_right.bind (run row11987Orientation.signs 27 0xb3626342643263b042a032a0a25050b863b7a0b760b7a38742b6b285b875a875b375b07582a34031b4706470b3705370437032708750))).map Grid.toRows)
private def box11987_4_gram39_run0 : Option (Grid 12) := box11987_4_gram39_run0Rows.map Grid.ofRows
private theorem box11987_4_gram39_run0_eq : (box11987_4_gram37_right.bind (run row11987Orientation.signs 27 0xb3626342643263b042a032a0a25050b863b7a0b760b7a38742b6b285b875a875b375b07582a34031b4706470b3705370437032708750)) = box11987_4_gram39_run0 := by decide +kernel

private theorem box11987_4_gram39_run : box11987_4_gram37_right.bind (run row11987Orientation.signs 27 0xb3626342643263b042a032a0a25050b863b7a0b760b7a38742b6b285b875a875b375b07582a34031b4706470b3705370437032708750) = box11987_4_gram39_run0 :=
  box11987_4_gram39_run0_eq

def box11987_4_gram39 : Tree 12 := .close 27 0xb3626342643263b042a032a0a25050b863b7a0b760b7a38742b6b285b875a875b375b07582a34031b4706470b3705370437032708750
private theorem box11987_4_gram39_checked : box11987_4_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram39_run (by decide +kernel)

def box11987_4_gram37 : Tree 12 := .split 14 0x90a4a9808450431090a4807376b24071a2507130a0b7b27670a5b250 0 7 (91775993041066) box11987_4_gram38 box11987_4_gram39
private theorem box11987_4_gram37_checked : box11987_4_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box11987_4_gram37_run box11987_4_gram37_left_eq box11987_4_gram37_right_eq box11987_4_gram38_checked box11987_4_gram39_checked

private def box11987_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_4_gram36_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_4_gram40_run0 : Option (Grid 12) := box11987_4_gram40_run0Rows.map Grid.ofRows
private theorem box11987_4_gram40_run0_eq : (box11987_4_gram36_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_4_gram40_run0 := by decide +kernel

private theorem box11987_4_gram40_run : box11987_4_gram36_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_4_gram40_run0 :=
  box11987_4_gram40_run0_eq

def box11987_4_gram40 : Tree 12 := .close 1 0x7150
private theorem box11987_4_gram40_checked : box11987_4_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box11987_4_gram40_run (by decide +kernel)

def box11987_4_gram36 : Tree 12 := .split 10 0x42a0a250a0b750b770a5b875a875b07550728750 0 5 (131840035407475) box11987_4_gram37 box11987_4_gram40
private theorem box11987_4_gram36_checked : box11987_4_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram36_run box11987_4_gram36_left_eq box11987_4_gram36_right_eq box11987_4_gram37_checked box11987_4_gram40_checked

def box11987_4_gram26 : Tree 12 := .split 3 0xb085a0856052 0 7 (76343521976153) box11987_4_gram27 box11987_4_gram36
theorem box11987_4_gram26_checked : box11987_4_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_4_gram26_run box11987_4_gram26_left_eq box11987_4_gram26_right_eq box11987_4_gram27_checked box11987_4_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
