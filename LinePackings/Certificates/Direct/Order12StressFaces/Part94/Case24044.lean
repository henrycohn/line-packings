module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Box09

/-! # Ordered-face row 24044

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree24044 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box24044_0) (.split (206004498580110) (box24044_1) (box24044_2))) (.split (208221114021707) (.split (207482242207841) (box24044_3) (.split (207851678114774) (box24044_4) (box24044_5))) (.split (208959985835573) (.split (208590549928640) (box24044_6) (box24044_7)) (.split (209329421742506) (box24044_8) (box24044_9))))

theorem tree24044_checked : tree24044.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24044_0_checked (CoherenceTree.withAngles_split_of box24044_1_checked box24044_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24044_3_checked (CoherenceTree.withAngles_split_of box24044_4_checked box24044_5_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box24044_6_checked box24044_7_checked) (CoherenceTree.withAngles_split_of box24044_8_checked box24044_9_checked))))

def case24044 : FaceCase 12 Order12.bounds tab12 where
  index := 24044
  code := ⟨"12 bcd,adef,afgh,aijb,bklf,belc,cJK,cKi,dhL,dLG,eGH,eIJf",12,0x281400284002040404000400411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x29023,0xf3655236,0x25633,0xc9d9445,0x755844,0xbbc9a55,0x6d1e54,0x95e064,0x8da674,0x168be885,0x2ac83,0x5d693,0x15742e95]⟩
  orientation := row24044Orientation
  cuts := row24044Cuts
  tree := tree24044
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree24044_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
