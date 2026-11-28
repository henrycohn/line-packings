module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case4956 : FaceCase 12 Order12.bounds tab12 where
  index := 4956
  code := ⟨"12 bcd,ade,afg,aghb,bif,cejkH,cIld,dlKF,eGj,fik,fjLH,gKh",12,0x814001210010400210021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441a55b8c28,0x3bd44645238,0x759864,0x6dde74,0x54a084,0x8cd694,0x524a3,0x3e8a3,0x55cb3,0x4eab3,0x16ace2c5,0x10952ed5,0x56ce3,0x5e8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 2], 2⟩,
    .sector ⟨6, [12, 14, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 10], 2⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 1⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 3⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 4⟩,
    .sector ⟨10, [8, 18, 20, 15, 4], 2⟩,
    .sector ⟨10, [8, 18, 20, 15, 4], 3⟩,
    .sector ⟨14, [6, 22, 21, 11], 2⟩,
    .sector ⟨14, [6, 22, 21, 11], 3⟩,
    .sector ⟨16, [8, 13, 18], 1⟩,
    .sector ⟨22, [12, 21, 14], 1⟩]
  tree := .box (.close 8 0x76a4a674a654645343a2536132707620)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5290 : FaceCase 12 Order12.bounds tab12 where
  index := 5290
  code := ⟨"12 bcd,ade,afg,aghb,bij,cjkl,clId,dIJK,eGHj,eiHkf,fjHl,fkg",12,0x405001210018500a10001001401004145,[0x8a920406,0x330804,0x8c03,0x1c613,0x699aca16,0x2b4e14,0x441b7ab8c28,0x3be96645238,0x659444,0x5dda54,0x745864,0x6c1e74,0x4a083,0x46693,0x524a3,0x5a8a3,0x4eab3,0x56eb3,0x4e2e3,0x566e3,0x424f3,0x4a8f3]⟩
  orientation := .signed 0x4cdb9d232c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051571c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c881c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001438c700000170907000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004184700000000000000000000000000003100200000020801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,18,0⟩,⟨0,14,18,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,14,2⟩,⟨6,19,14,21,2⟩,⟨6,17,21,23,2⟩,⟨6,9,23,13,2⟩,⟨6,11,13,16,2⟩,⟨12,20,16,18,8⟩,⟨14,21,18,20,10⟩,⟨14,15,20,10,18⟩,⟨8,7,22,12,3⟩,⟨10,18,17,14,6⟩,⟨19,16,19,21,11⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨7,13,9,17,3⟩,⟨7,3,7,3,1⟩]
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [14, 2, 0, 12], 1⟩,
    .sector ⟨10, [4, 18, 20, 22], 2⟩,
    .sector ⟨12, [4, 22, 17, 6], 2⟩,
    .sector ⟨12, [22, 17, 6, 4], 2⟩,
    .sector ⟨18, [8, 16, 15, 20, 10], 3⟩,
    .fan ⟨18,8,16,15⟩,
    .fan ⟨18,16,15,20⟩]
  tree := .box (.close 6 0x312021a832b6a17481747143)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5831 : FaceCase 12 Order12.bounds tab12 where
  index := 5831
  code := ⟨"12 bcd,ade,afg,aghb,bijf,cejkH,cIld,dlF,eGj,eikf,fjL,gKh",12,0x814001010010500210021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441a55b8c28,0x3bd44645238,0x759864,0x6dde74,0x4a083,0x2a483,0x4d693,0x46693,0x524a3,0x7de8a4,0xad9cb4,0x4eab3,0x16ace2c5,0x10952ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 1⟩,
    .sector ⟨10, [8, 18, 20, 15, 4], 3⟩,
    .sector ⟨10, [20, 15, 4, 8, 18], 1⟩,
    .sector ⟨12, [17, 22, 6, 4], 2⟩,
    .sector ⟨14, [6, 22, 11], 2⟩,
    .sector ⟨18, [16, 20, 10, 8], 1⟩,
    .fan ⟨18,20,10,8⟩,
    .fan ⟨18,10,8,16⟩]
  tree := .box (.close 6 0xa8758765a894a85487546583)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5832 : FaceCase 12 Order12.bounds tab12 where
  index := 5832
  code := ⟨"12 bcd,ade,afg,aghb,bijf,cejkH,cIld,dlKF,eGj,eikf,fjLH,gKh",12,0x814001210010500210021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441a55b8c28,0x3bd44645238,0x759864,0x6dde74,0x4a083,0x2a483,0x4d693,0x46693,0x524a3,0x3e8a3,0x55cb3,0x4eab3,0x16ace2c5,0x10952ed5,0x56ce3,0x5e8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 3⟩,
    .sector ⟨12, [17, 22, 6, 4], 2⟩,
    .sector ⟨14, [6, 22, 21, 11], 2⟩,
    .sector ⟨14, [6, 22, 21, 11], 3⟩,
    .sector ⟨18, [16, 20, 10, 8], 1⟩,
    .fan ⟨18,20,10,8⟩,
    .fan ⟨18,10,8,16⟩]
  tree := .box (.close 3 0xa854a8535361)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6187 : FaceCase 12 Order12.bounds tab12 where
  index := 6187
  code := ⟨"12 bcd,ade,afg,aghb,bijkf,cek,clId,dIJ,eGH,eHl,elf,gkj",12,0x504000014008100a10001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441b79b8c28,0x3be56645238,0xcb51445,0xbadda55,0x745864,0x6c1e74,0x93e084,0xa5a484,0x2a883,0x55693,0x8ba694,0x9dea94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 4⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 1⟩,
    .sector ⟨8, [18, 20, 10, 2, 16], 1⟩,
    .sector ⟨8, [18, 20, 10, 2, 16], 2⟩,
    .sector ⟨16, [8, 13, 15], 1⟩,
    .sector ⟨22, [12, 20, 18], 1⟩,
    .sector ⟨22, [12, 20, 18], 2⟩]
  tree := .box (.close 6 0x9165659496a1a6919681a641)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6188 : FaceCase 12 Order12.bounds tab12 where
  index := 6188
  code := ⟨"12 bcd,ade,afg,aghb,bijkf,cek,clId,dIJ,eGH,eHlk,ejlf,gkj",12,0x504001014008100a10001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441b79b8c28,0x3be56645238,0xcb51445,0xbadda55,0x745864,0x6c1e74,0x93e084,0x52483,0x2a883,0x55693,0x8ba694,0x4ea93,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 4⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 1⟩,
    .sector ⟨16, [8, 13, 15], 1⟩,
    .sector ⟨20, [22, 10, 8, 18], 1⟩,
    .sector ⟨22, [12, 20, 18], 1⟩,
    .sector ⟨22, [12, 20, 18], 2⟩,
    .fan ⟨20,8,18,22⟩,
    .fan ⟨20,10,8,18⟩]
  tree := .box (.close 7 0x51b4b1a4b594b16464a1a6919681)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6191 : FaceCase 12 Order12.bounds tab12 where
  index := 6191
  code := ⟨"12 bcd,ade,afg,aghb,bijkf,cekl,clId,dJK,eGj,eiHk,ejHlf,fkg",12,0x405001214018100210001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x441b7ab8c28,0x3be96645238,0x659444,0x5dda54,0xe9c5865,0xd849e75,0x4a083,0x52483,0x2a883,0x55693,0x46693,0x4ea93,0x5a8a3,0x56eb3,0x566e3,0x4a8f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 20, 10], 3⟩,
    .sector ⟨10, [4, 8, 20, 22], 2⟩,
    .sector ⟨12, [4, 22, 17, 6], 2⟩,
    .sector ⟨12, [4, 22, 17, 6], 3⟩,
    .sector ⟨12, [17, 6, 4, 22], 1⟩,
    .sector ⟨14, [6, 19, 21], 2⟩,
    .sector ⟨16, [8, 13, 18], 1⟩,
    .sector ⟨22, [20, 12, 10], 1⟩,
    .fan ⟨18,20,8,16⟩,
    .fan ⟨20,8,18,15⟩]
  tree := .box (.close 7 0x321032a821a6a67464a183a1a361)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6358 : FaceCase 12 Order12.bounds tab12 where
  index := 6358
  code := ⟨"12 bcd,ade,afg,aghib,bif,ceHj,cjkd,dFl,dle,fkg,gjL,hKi",12,0x850001040001400014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x649444,0x5cda54,0x72d31bd1868,0x859c64,0x6d6d0429e78,0x7de274,0x12a5dea5,0xeb566b5,0x524c3,0x4ead3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨10, [4, 8, 15, 18], 2⟩,
    .sector ⟨12, [4, 18, 20, 6], 2⟩,
    .sector ⟨22, [14, 21, 16], 1⟩]
  tree := .box (.close 1 0xa762)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6360 : FaceCase 12 Order12.bounds tab12 where
  index := 6360
  code := ⟨"12 bcd,ade,afg,aghib,bif,ceHj,ckd,dFJ,dle,fHLk,gjL,iJK",12,0xa40001040008400014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0xca49445,0xb9d5a55,0x72d31bd1868,0x10b4dc65,0x6d6d0429e78,0xf95e275,0x49ea3,0x3a6b3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 10], 2⟩,
    .sector ⟨8, [16, 10, 2], 1⟩,
    .sector ⟨14, [6, 11, 19], 1⟩,
    .sector ⟨18, [10, 15, 23, 20], 3⟩,
    .sector ⟨18, [15, 23, 20, 10], 2⟩,
    .sector ⟨22, [16, 19, 21], 2⟩]
  tree := .box (.close 8 0x8650508685766581657185a750835163)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6361 : FaceCase 12 Order12.bounds tab12 where
  index := 6361
  code := ⟨"12 bcd,ade,afg,aghib,bif,ceHj,ckd,dFJl,dle,fHLk,gjL,hJKi",12,0xa50001040008400014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0xca49445,0xb9d5a55,0x72d31bd1868,0x859c64,0x6d6d0429e78,0x7de274,0x49ea3,0x3a6b3,0x5a6e3,0x4aef3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨8, [16, 10, 2], 1⟩,
    .sector ⟨14, [6, 11, 19, 22], 1⟩,
    .sector ⟨20, [12, 18, 23], 2⟩,
    .fan ⟨18,10,15,23⟩]
  tree := .box (.close 2 0xb6756583)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6362 : FaceCase 12 Order12.bounds tab12 where
  index := 6362
  code := ⟨"12 bcd,ade,afg,aghib,bif,ceHj,ckd,dFJl,dle,fHk,gjL,hKi",12,0x850001040008400014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0xca49445,0xb9d5a55,0x72d31bd1868,0x859c64,0x6d6d0429e78,0x7de274,0x49ea3,0x3a6b3,0xb566e4,0x952ef4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨8, [16, 10, 2], 1⟩,
    .sector ⟨14, [6, 11, 19, 22], 1⟩,
    .sector ⟨14, [11, 19, 22, 6], 2⟩,
    .sector ⟨20, [12, 18, 23], 2⟩]
  tree := .box (.close 2 0xb6756583)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6363 : FaceCase 12 Order12.bounds tab12 where
  index := 6363
  code := ⟨"12 bcd,ade,afg,aghib,bif,ceHj,ckd,dFl,dle,fLk,gjL,hJKi",12,0xa50001040000400014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0xca49445,0xb9d5a55,0x72d31bd1868,0x859c64,0x6d6d0429e78,0x7de274,0x95dea4,0x75a6b4,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 10], 2⟩,
    .sector ⟨8, [16, 10, 2], 1⟩,
    .sector ⟨14, [6, 11, 22], 1⟩,
    .sector ⟨20, [12, 18, 23], 2⟩]
  tree := .box (.close 12 0x5183857387635163865376535361658085b7b57650835163)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
