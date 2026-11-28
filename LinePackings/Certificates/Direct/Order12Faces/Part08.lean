module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case13986 : FaceCase 12 Order12.bounds tab12 where
  index := 13986
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,ceH,cHlK,dFGLi,dhLj,die,eLG,gHIK",12,0x8a40000840101404040a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x448c24,0x3cd234,0x63d444,0x5b9a54,0x41c63,0x4a063,0x3e273,0x46673,0x14bc2485,0x138daa95,0x59ec3,0x56cc3,0x5e8d3,0x3aed3,0x42ee3,0x5a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨14, [6, 11, 13, 23, 16], 1⟩]
  tree := .box (.close 1 0x9053)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case13988 : FaceCase 12 Order12.bounds tab12 where
  index := 13988
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,ceH,cHlK,dFGi,dhLj,die,eLG,gIK",12,0x8840000840101404040a1000411004145,[0x4520405,0x33969ab0808,0x8c03,0x1c613,0x34aca15,0x2b68853ce18,0x448c24,0x3cd234,0x63d444,0x5b9a54,0x41c63,0x4a063,0x3e273,0x46673,0x14bc2485,0x138daa95,0xb45ec4,0x56cc3,0x5e8d3,0x742ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨12, [15, 22, 21, 4], 2⟩,
    .sector ⟨14, [6, 11, 13, 16], 2⟩,
    .sector ⟨16, [6, 14, 23, 18], 2⟩,
    .sector ⟨22, [17, 21, 12], 1⟩]
  tree := .box (.close 4 0xb3a6a376a381a871)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14161 : FaceCase 12 Order12.bounds tab12 where
  index := 14161
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,cekI,clh,dgi,dhlF,dke,ejLf,gKi",12,0x844001014000140484041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x448c24,0x3cd234,0x65ab33c5448,0x5c0d2a5da58,0x41c63,0x3e273,0x52483,0x2a883,0x55693,0x4ea93,0x8de8a4,0xada0b4,0x742cc4,0xbc5ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨16, [14, 22, 11, 6], 2⟩,
    .fan ⟨20,10,8,18⟩]
  tree := .box (.close 1 0x9785)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14162 : FaceCase 12 Order12.bounds tab12 where
  index := 14162
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,cekI,clh,dgli,dhlF,dke,ejLf,gKih",12,0x854001014000140484041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x448c24,0x3cd234,0x65ab33c5448,0x5c0d2a5da58,0x41c63,0x3e273,0x52483,0x2a883,0x55693,0x4ea93,0x8de8a4,0xada0b4,0x3acc3,0x5ded3,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨16, [14, 22, 11, 6], 2⟩,
    .fan ⟨20,10,8,18⟩]
  tree := .box (.close 1 0x9785)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14163 : FaceCase 12 Order12.bounds tab12 where
  index := 14163
  code := ⟨"12 bcd,ade,afg,ahijb,bjkf,cekIg,cfh,dgl,dlF,dke,ejLf,hKi",12,0x850001014000140084041010411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x448c24,0x3cd234,0x31443,0x2da53,0x859c64,0x952ef6ae068,0x7de274,0x8a98eb56678,0x52483,0x2a883,0x55693,0x4ea93,0x8de8a4,0xada0b4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨10, [8, 20, 17, 12, 4], 2⟩,
    .sector ⟨10, [8, 20, 17, 12, 4], 3⟩,
    .sector ⟨10, [20, 17, 12, 4, 8], 2⟩,
    .sector ⟨10, [17, 12, 4, 8, 20], 1⟩,
    .sector ⟨14, [6, 12, 22], 1⟩,
    .sector ⟨14, [12, 22, 6], 1⟩,
    .sector ⟨16, [6, 22, 11], 2⟩,
    .sector ⟨20, [8, 18, 23, 10], 2⟩,
    .sector ⟨20, [18, 23, 10, 8], 1⟩,
    .sector ⟨22, [21, 16, 14], 1⟩,
    .fan ⟨20,10,8,18⟩]
  tree := .box (.close 9 0x86b486a4a894b694a694b984965496535390)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14752 : FaceCase 12 Order12.bounds tab12 where
  index := 14752
  code := ⟨"12 bcd,ade,afg,ahijb,bkf,ceJl,clh,dgi,dhlK,dKF,eIJ,fig",12,0x45002804000840404041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x452375c8c28,0x3cd56855238,0x659444,0x5dda54,0x41c63,0x956064,0x3e273,0x8d2674,0x54e884,0xac9694,0x742cc4,0xbc5ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 20, 10], 1⟩,
    .sector ⟨8, [2, 20, 10], 2⟩,
    .sector ⟨16, [14, 22, 21, 6], 2⟩,
    .sector ⟨18, [6, 21, 11], 2⟩,
    .sector ⟨22, [10, 16, 12], 1⟩]
  tree := .box (.close 8 0x7531518085a975a975a851835083a591)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14753 : FaceCase 12 Order12.bounds tab12 where
  index := 14753
  code := ⟨"12 bcd,ade,afg,ahijb,bkf,ceJl,clh,dgli,dhlK,dKF,eIJ,fihg",12,0x55002804000840404041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x452375c8c28,0x3cd56855238,0x659444,0x5dda54,0x41c63,0x956064,0x3e273,0x8d2674,0x54e884,0xac9694,0x3acc3,0x5ded3,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 20, 10], 2⟩,
    .sector ⟨18, [6, 21, 11], 2⟩,
    .sector ⟨20, [8, 17, 19], 1⟩,
    .sector ⟨22, [10, 16, 14, 12], 1⟩,
    .sector ⟨22, [10, 16, 14, 12], 2⟩]
  tree := .box (.close 8 0x91858175518451838453538185718590)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14754 : FaceCase 12 Order12.bounds tab12 where
  index := 14754
  code := ⟨"12 bcd,ade,afg,ahijb,bkf,ceJlg,cflh,dgi,dhlK,dKF,eIJ,fig",12,0x45002804000840404041010411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x452375c8c28,0x3cd56855238,0x31443,0x2da53,0x41c63,0x956064,0x3e273,0x8d2674,0x54e884,0xac9694,0x32ca3,0x5dab3,0x742cc4,0xbc5ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [8, 19, 22, 12, 4], 1⟩]
  tree := .box (.close 1 0x9041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14755 : FaceCase 12 Order12.bounds tab12 where
  index := 14755
  code := ⟨"12 bcd,ade,afg,ahijb,bkf,ceJlg,cflh,dgl,dlK,dKF,eIJ,fihg",12,0x55002804000840004041010411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x452375c8c28,0x3cd56855238,0x31443,0x2da53,0x859c64,0x956064,0x7de274,0x8d2674,0x54e884,0xac9694,0x32ca3,0x5dab3,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [8, 19, 22, 12, 4], 1⟩]
  tree := .box (.close 1 0x9041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case14756 : FaceCase 12 Order12.bounds tab12 where
  index := 14756
  code := ⟨"12 bcd,ade,afg,ahijb,bkf,ceJlg,cflh,dgli,dhlK,dKF,eIJ,fihg",12,0x55002804000840404041010411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x452375c8c28,0x3cd56855238,0x31443,0x2da53,0x41c63,0x956064,0x3e273,0x8d2674,0x54e884,0xac9694,0x32ca3,0x5dab3,0x3acc3,0x5ded3,0x42ce3,0x5e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [8, 19, 22, 12, 4], 1⟩]
  tree := .box (.close 1 0x9041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15331 : FaceCase 12 Order12.bounds tab12 where
  index := 15331
  code := ⟨"12 bcd,ade,afgh,ahib,bijFG,ckJE,cEl,cld,dje,eiKF,fLJ,gKh",12,0x814002010010900014001408421004145,[0x22a976a0408,0x338804,0x8c03,0x1c613,0x1a596aaca18,0x2bce14,0x440c24,0x3c5234,0x625444,0x759844,0x5a1a54,0x6dde54,0x212ad9c66,0x1f7a4e276,0x4a083,0x2e483,0x4d493,0x46693,0x4e8a3,0x564b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 18, 11, 13], 3⟩,
    .sector ⟨8, [16, 18, 11, 13, 2], 3⟩,
    .sector ⟨8, [11, 13, 2, 16, 18], 1⟩,
    .sector ⟨10, [4, 20, 19, 9], 1⟩,
    .sector ⟨18, [16, 21, 11, 8], 1⟩,
    .sector ⟨22, [12, 21, 14], 1⟩,
    .fan ⟨18,21,11,8⟩,
    .fan ⟨18,11,8,16⟩]
  tree := .box (.close 10 0x80a5a085a0845084405140a85086a894a854a062)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15333 : FaceCase 12 Order12.bounds tab12 where
  index := 15333
  code := ⟨"12 bcd,ade,afgh,ahib,bijFG,ckJE,cElh,cgld,dje,eiKF,fLJ,gKh",12,0x814002010010900014041408421004145,[0x22a976a0408,0x338804,0x8c03,0x1c613,0x1a596aaca18,0x2bce14,0x440c24,0x3c5234,0x625444,0x39843,0x5a1a54,0x35e53,0x212ad9c66,0x1f7a4e276,0x4a083,0x2e483,0x4d493,0x46693,0x4e8a3,0x564b3,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [16, 18, 11, 13, 2], 3⟩,
    .sector ⟨8, [11, 13, 2, 16, 18], 1⟩,
    .sector ⟨10, [4, 20, 19, 9], 1⟩,
    .sector ⟨18, [16, 21, 11, 8], 1⟩,
    .sector ⟨22, [12, 21, 14], 1⟩,
    .fan ⟨18,21,11,8⟩,
    .fan ⟨18,11,8,16⟩]
  tree := .box (.close 10 0x80a5a085508440a8a0865086a894a854a062a652)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
