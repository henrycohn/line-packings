module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Box07

/-! # Ordered-face row 24082

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree24082 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box24082_0) (box24082_1)) (.split (208221114021707) (.split (207482242207841) (box24082_2) (box24082_3)) (.split (208959985835573) (.split (208590549928640) (box24082_4) (box24082_5)) (.split (209329421742506) (box24082_6) (box24082_7))))

theorem tree24082_checked : tree24082.withAngles row24082Pattern row24082Orientation.signs row24082Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24082_0_checked box24082_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24082_2_checked box24082_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24082_4_checked box24082_5_checked) (CoherenceTree.withAngles_split_of box24082_6_checked box24082_7_checked))))

def case24082 : FaceCase 12 Order12.bounds tab12 where
  index := 24082
  code := ⟨"12 bcd,adef,afgh,aijb,bklf,belc,clJ,cKi,dhL,dGk,ejH,eIgf",12,0x85401204002040404000400411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0x659444,0xeacd845,0x5dda54,0xd951e55,0x126de065,0x11b32675,0x168be885,0x2ac83,0x5d693,0x15742e95]⟩
  orientation := row24082Orientation
  cuts := row24082Cuts
  tree := tree24082
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree24082_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
